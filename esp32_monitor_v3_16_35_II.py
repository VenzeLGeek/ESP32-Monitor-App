"""
ESP32 Monitor v3.12.0 — clean DS-default architecture
=====================================================
Companion app for ESP32 firmware v3..0 (esp32_S_v3_0_0.ino /
esp32_S2_v3_0_0.ino).

CLEAN ARCHITECTURE (vs v3.11.3):
  - GONE: sliding-window auto-detect, started_at_ts cooldown checks,
    RESET-detected log spam.
  - GONE: 0xFFFF-prefix-blocks-auto-connect heuristic — the firmware now
    advertises the 0xFFFF manufacturer payload BOTH in the DS path AND
    during the 1-min Normal window after every RESET, so we always want
    to auto-connect when we see a target plate.
  - KEEPT: passive parsing of the 0xFFFF manufacturer-data adv (DS-active
    status update on the SLEEPING card).
  - KEPT: auto-popup on connect, plate-side filename sync, recording wizard,
    Files & Data popup, full email/Wi-Fi/alert config UI.

PLATE BEHAVIOUR THIS APP RELIES ON (firmware v3.0.0):
  - After every RESET / cold boot, the plate opens a 1-minute "Normal
    window" with full BLE / GATT up.  Python sees the advert → auto-connects
    → plate stays in Normal forever (its onConnect cancels the countdown).
  - If no client connects during the 1-min window, the plate enters
    Deep Sleep for cfg.measureInterval seconds.
  - On every DS-cycle wake the plate fires a brief (~1.5s) connection-less
    advert with the 0xFFFF manufacturer payload, which Python parses
    passively and uses to update the SLEEPING card ("DS-active T=27.4 …
    last seen HH:MM:SS").
  - START_DS_COUNTDOWN:N → plate sleeps after N s.  STAY_NORMAL → cancel.

Single file, plain stdlib + bleak + matplotlib + tkinter.
"""

import asyncio
import struct
import threading
import os
import sys
import re
import platform
import json
import time
import shutil
import socket
import zipfile
from datetime import datetime, timezone
from collections import deque

import tkinter as tk
from tkinter import ttk, filedialog, messagebox

from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
from matplotlib.figure import Figure
from bleak import BleakScanner, BleakClient
import csv

# ---------------------------------------------------------------
IS_WIN = platform.system() == "Windows"
IS_MAC = platform.system() == "Darwin"

# v3.16.31: Windows DPI awareness — by default Windows scales blurry
# bitmaps for non-DPI-aware processes on high-resolution displays.
# Enabling Per-Monitor v2 DPI awareness makes Tkinter render crisp text
# at native resolution. macOS handles Retina scaling automatically, so
# only Windows needs this hack.
if IS_WIN:
    try:
        from ctypes import windll
        # Per-Monitor v2 (Windows 10 1703+)
        try:
            windll.shcore.SetProcessDpiAwareness(2)
        except Exception:
            # Fallback to System DPI Aware (Windows 8.1+)
            try:
                windll.shcore.SetProcessDpiAwareness(1)
            except Exception:
                windll.user32.SetProcessDPIAware()
    except Exception:
        pass
# v3.16.27: detect whether we're running inside a bundled .app /
# .exe (PyInstaller / py2app set sys.frozen).  Bundled Tcl/Tk on
# macOS renders tk.Frame backgrounds as the system control colour
# regardless of bg=, so we add visible borders to all panels in
# this mode to keep the UI readable.
IS_BUNDLED = bool(getattr(sys, "frozen", False))
if IS_MAC:
    os.environ["NSRequiresAquaSystemAppearance"] = "Yes"

APP_VERSION = "v3.16.35_II"

# ---------------------------------------------------------------
TARGET_NAMES  = {"S", "S1", "S2", "S3", "S4", "S5", "S6"}
WEB_CHAR_UUID = "0000fff1-0000-1000-8000-00805f9b34fb"
LOG_CHAR_UUID = "0000fff2-0000-1000-8000-00805f9b34fb"
SETTINGS_FILE = os.path.join(os.path.expanduser("~"), ".esp32_monitor_settings.json")

SLOT_COLORS = ["#4ade80", "#60a5fa", "#f87171", "#fbbf24",
               "#c084fc", "#34d399", "#fb923c", "#a78bfa"]

# v3.10.2: SMTP server auto-detect from sender email domain
SMTP_PROVIDERS = {
    "gmail.com":     ("smtp.gmail.com",         465),  # SSL direct
    "outlook.com":   ("smtp-mail.outlook.com",  587),  # STARTTLS
    "hotmail.com":   ("smtp-mail.outlook.com",  587),
    "live.com":      ("smtp-mail.outlook.com",  587),
    "yahoo.com":     ("smtp.mail.yahoo.com",    465),
    "yandex.ru":     ("smtp.yandex.ru",         465),
    "yandex.com":    ("smtp.yandex.com",        465),
    "mail.ru":       ("smtp.mail.ru",           465),
    "icloud.com":    ("smtp.mail.me.com",       587),
    "me.com":        ("smtp.mail.me.com",       587),
}
def auto_smtp_for(email_addr):
    """Return (host, port) for given email or (None, None) if domain unknown."""
    if not email_addr or "@" not in email_addr:
        return None, None
    domain = email_addr.rsplit("@", 1)[-1].lower().strip()
    return SMTP_PROVIDERS.get(domain, (None, None))


# v3.16.31: per-device email / Wi-Fi configuration popup.
# Stores credentials under settings["device_email_configs"][mac].
def DevicePopup_open_email_dialog(app, dev, parent_pop):
    """Open a Wi-Fi/SMTP configuration dialog for a single device.

    Used when settings.wifi_mode == "individual"; lets the user assign
    a unique Wi-Fi SSID/password and SMTP account to each ESP32 board.
    The values are pushed to the device immediately via the same
    EMAIL: / WIFI: BLE commands as the global config flow.
    """
    pop = tk.Toplevel(parent_pop or app.root)
    pop.title(f"Email & Wi-Fi — {dev.label}")
    pop.configure(bg=T["panel"])
    pop.resizable(False, True)
    pop.grab_set()
    center_popup(pop, 520, 540, parent_pop or app.root)

    mac = dev.address
    cfgs = app.settings.setdefault("device_email_configs", {})
    cfg = dict(cfgs.get(mac, {}))

    tk.Label(pop, text=f"  Email & Wi-Fi — {dev.label}",
             bg=T["accentd"],
             fg="#ffffff" if T.get("name") != "light" else T["accent"],
             font=(FONT_FAMILY, 12, "bold"),
             pady=12, anchor="w").pack(side="top", fill="x")

    body = tk.Frame(pop, bg=T["panel"])
    body.pack(fill="both", expand=True, padx=20, pady=14)

    ssid_v   = tk.StringVar(value=cfg.get("wifi_ssid", ""))
    wpass_v  = tk.StringVar(value=cfg.get("wifi_pass", ""))
    sender_v = tk.StringVar(value=cfg.get("email_from", ""))
    epass_v  = tk.StringVar(value=cfg.get("smtp_pass", ""))
    recip_v  = tk.StringVar(value=cfg.get("email_to", ""))

    def add_row(label, var, show=None):
        r = tk.Frame(body, bg=T["panel"]); r.pack(fill="x", pady=4)
        tk.Label(r, text=label, bg=T["panel"], fg=T["sub2"],
                 font=FONT_SM, anchor="w", width=20).pack(side="left")
        e = tk.Entry(r, textvariable=var, font=FONT_SM, width=28,
                     bg=T["card2"], fg=T["text"],
                     insertbackground=T["text"], relief="flat",
                     highlightthickness=1,
                     highlightbackground=T["border"],
                     highlightcolor=T["accent"], bd=0)
        if show: e.configure(show=show)
        e.pack(side="right", fill="x", expand=True)

    add_row("Wi-Fi SSID:",      ssid_v)
    add_row("Wi-Fi password:",  wpass_v, show="•")
    add_row("Sender email:",    sender_v)
    add_row("Sender app pwd:",  epass_v, show="•")
    add_row("Recipient email:", recip_v)

    smtp_info = tk.StringVar(value="")
    def upd_smtp(*_):
        host, port = auto_smtp_for(sender_v.get().strip())
        if host:
            smtp_info.set(f"SMTP: {host}:{port}  (auto-detected)")
        elif "@" in sender_v.get():
            smtp_info.set("Unknown email provider")
        else:
            smtp_info.set("")
    sender_v.trace_add("write", upd_smtp); upd_smtp()
    tk.Label(body, textvariable=smtp_info, bg=T["panel"], fg=T["sub"],
             font=FONT_XS, anchor="w").pack(fill="x", pady=(6, 4))

    info = tk.Label(body,
        text=("These credentials are stored locally and pushed to this "
              "specific board only. Other boards keep their own profile."),
        bg=T["panel"], fg=T["sub"], font=FONT_XS,
        justify="left", wraplength=480, anchor="w")
    info.pack(fill="x", pady=(6, 6))

    foot = tk.Frame(pop, bg=T["panel"]); foot.pack(side="bottom", fill="x")
    tk.Frame(foot, bg=T["border"], height=1).pack(fill="x")
    bar = tk.Frame(foot, bg=T["panel"]); bar.pack(fill="x", padx=20, pady=12)

    def save_only():
        host, port = auto_smtp_for(sender_v.get().strip())
        new = {
            "wifi_ssid":  ssid_v.get().strip(),
            "wifi_pass":  wpass_v.get(),
            "email_from": sender_v.get().strip(),
            "smtp_user":  sender_v.get().strip(),
            "smtp_pass":  epass_v.get(),
            "email_to":   recip_v.get().strip() or sender_v.get().strip(),
            "smtp_host":  host or "",
            "smtp_port":  port or 465,
        }
        cfgs[mac] = new
        try: save_settings(app.settings)
        except Exception: pass
        try: app.toast.show(f"Saved for {dev.label}", "ok")
        except Exception: pass

    def save_and_push():
        save_only()
        new = cfgs.get(mac, {})
        if not (new.get("wifi_ssid") and new.get("email_from") and new.get("smtp_pass")):
            try: app.toast.show("Wi-Fi / email fields incomplete", "warn")
            except Exception: pass
            return
        async def _push():
            try:
                await app._push_email_config_to_dev(dev, override=new)
                await asyncio.sleep(0.3)
                await app._enqueue_ble(dev, b"EMAIL:TEST")
            except Exception:
                pass
        try:
            asyncio.run_coroutine_threadsafe(_push(), app.loop)
            app.toast.show(f"Pushed to {dev.label}", "ok")
        except Exception: pass

    mkbtn(bar, "  Save & Push  ", save_and_push,
          style="success").pack(side="right")
    mkbtn(bar, "Save", save_only, style="primary").pack(side="right", padx=(0, 8))
    mkbtn(bar, "Cancel", pop.destroy, style="ghost").pack(side="right", padx=(0, 8))


# Recording intervals supported by firmware (1 .. 86400 sec).
INTERVAL_OPTIONS = [
    ("1 sec",   1),
    ("5 sec",   5),
    ("10 sec",  10),
    ("30 sec",  30),
    ("1 min",   60),
    ("5 min",   300),
    ("10 min",  600),
    ("30 min",  1800),
    ("1 hour",  3600),
    ("6 hours", 21600),
    ("24 hours", 86400),
]

# v3.16.24: battery runtime estimator.
#
# Average ESP32 current depends on the power-mode AND, crucially, on
# the measurement interval when Deep Sleep is chosen — the plate is
# only awake during the wake-window (~2.5 s @ ~80 mA), the rest of
# the period it sleeps at micro-amps.  So a DS plate with a 1-minute
# interval consumes much more than the same plate with a 1-hour
# interval.  Normal and Light Sleep do not depend on the interval —
# the radio stays on continuously.
# v3.16.31: model parameters calibrated against measured ESP32 dev-board
# behaviour on a Xiaomi Magnetic 6000 mAh power bank.  This applies to ANY
# USB-powered ESP32 development board (DevKitC, NodeMCU-32S, ESP32 Universal
# Node and similar), not only DevKitC --- they all carry the same
# class of parasitic components on the USB 5 V rail.  A bare ESP32-WROOM
# module without these peripherals would be ~1000x lower in DS idle, but
# is rarely used in real deployments.
WAKE_DUR_S        = 4.0    # boot (~100 ms) + I2C/ADC (~10 ms) + ~4 s BLE advert
WAKE_PEAK_MA      = 80.0   # average current during the wake / advertising window
# SMART-WAKE (firmware v3.3.7_email_v2) model:
# Every DS wake is two-stage.  Stage 1 (always) is the silent measure +
# BLE-broadcast path — identical in time and current to the email-OFF
# baseline above (4 s @ 80 mA).  Stage 2 is conditional: it only fires
# when at least one configured threshold (T/H/Soil LOW/HIGH) is crossed
# AND that channel's 5-min per-channel cooldown has elapsed.  Cooldowns
# live in RTC_DATA_ATTR memory so they survive Deep Sleep, which keeps
# an unchanging alert state from re-firing every wake.
#
# Stage 2 burns ~10 s at ~120 mA (Wi-Fi cold associate ~250 mA peak,
# SMTPS TLS handshake + DATA ~80 mA, TX power reduced to 8.5 dBm).
# Per actual ALERT EVENT (not per wake!) the extra charge is therefore
# 10 s × 120 mA × 1 hour / 3600 s = ~0.333 mAh.
#
# Net effect: when no alert fires, EMAIL_AWAKE drain == email-OFF drain.
# When alerts fire occasionally (e.g. once a day for a plant whose soil
# drifts past threshold) the extra drain is a few hundred µAh — basically
# imperceptible over a multi-week mission.
STAGE2_DUR_S       = 10.0   # Wi-Fi cold-associate + SMTPS + cleanup
STAGE2_AVG_MA      = 120.0  # peak-weighted average during Stage 2
SMART_ALERT_COOLDOWN_S = 300  # firmware lastAlertEpoch[6] cooldown (sec)
# Backwards-compat aliases (some older v1 wizard code references these).
EMAIL_AWAKE_DUR_S  = STAGE2_DUR_S
EMAIL_AWAKE_AVG_MA = STAGE2_AVG_MA
# v3.16.35_II: Deep Sleep idle current — MEASURED on oscilloscope
# Rohde & Schwarz RTO 6 (podľa bakalárskej práce):
DEEP_SLEEP_IDLE_DEVKIT    = 6.86   # ESP32 DevKitC V4 (AMS1117 LDO + CP2102 + LED)
DEEP_SLEEP_IDLE_UNIVERSAL = 3.94   # ESP32 Universal Node (low-power, bez USB-UART)
DEEP_SLEEP_IDLE_MA = DEEP_SLEEP_IDLE_DEVKIT   # default ak typ dosky nie je známy

# v3.16.35_II: výber dosky v okne záznamu -> meraný Deep Sleep prúd
BOARD_IDLE = {
    "ESP32 DevKitC V4":     DEEP_SLEEP_IDLE_DEVKIT,      # 6.86 mA
    "ESP32 Universal Node": DEEP_SLEEP_IDLE_UNIVERSAL,   # 3.94 mA
    "Iné (neznáme)":        None,                        # bez merania -> bez odhadu
}

def deep_sleep_idle_for(name):
    """Measured Deep Sleep idle current by board: DevKitC (S) = 6.86 mA,
    Universal Node (S2) = 3.94 mA."""
    n = (name or "").upper().strip()
    if "UNIVERSAL" in n or "NODE" in n or n in ("S2", "S3", "S4", "S5", "S6"):
        return DEEP_SLEEP_IDLE_UNIVERSAL
    return DEEP_SLEEP_IDLE_DEVKIT

# Effective-capacity multiplier per battery type, accounting for
# boost / LDO losses between cell terminals and the 3.3 V rail.
BATTERY_TYPES = {
    "Li-ion powerbank (USB 5V)":      0.65,  # cell → boost → LDO
    "LiPo direct (3.7V)":             0.85,  # cell → LDO only
    "NiMH pack (4×AA, 4.8V)":         0.70,
    "Alkaline (4×AA, 6V)":            0.55,  # high internal resistance
    "Lead-acid (12V)":                0.80,
}

# Self-discharge rate per month (fraction of nominal capacity that
# leaks even with NO load attached).  At very long Deep-Sleep cycles
# this term dominates the runtime estimate — without it the model
# would predict multi-year runtimes that are physically impossible.
SELF_DISCHARGE_PER_MONTH = {
    "Li-ion powerbank (USB 5V)":  0.05,    # 5 % /month — typical Li-ion
    "LiPo direct (3.7V)":         0.05,
    "NiMH pack (4×AA, 4.8V)":     0.30,    # standard NiMH; LSD types are far lower
    "Alkaline (4×AA, 6V)":        0.0025,  # ~3 % /year
    "Lead-acid (12V)":            0.05,
}

def avg_current_for_mode(psave_code, interval_s=60,
                         email_awake=False, alerts_per_day=0.0, idle_ma=None):
    """Return the average current (mA) for the chosen power mode and
    measurement interval.  Only Deep Sleep is interval-sensitive.

    SMART-WAKE model (firmware v3.3.7_email_v2):
      - email_awake=False → silent baseline DS path: WAKE_DUR_S @ WAKE_PEAK_MA
        per measureInterval.  Identical to firmware emailEnabled=0 behaviour.
      - email_awake=True  → SAME baseline path (Stage 1 always-runs) PLUS
        a per-alert-EVENT contribution: STAGE2_DUR_S × STAGE2_AVG_MA mAh
        spread over 24 h, weighted by alerts_per_day.

        alerts_per_day is the *expected* rate of distinct alert events per
        day. A plant whose soil sits 5 % above the LOW threshold all day
        produces ~0 alerts/day after the initial firing (cooldown blocks
        re-fires).  A noisy sensor that bounces around a threshold every
        few minutes may produce 24-288 alerts/day before the 5-min
        cooldown caps it (24 hours × 12 firings/h = 288 max).

    When alerts_per_day == 0, Deep Sleep + email_awake == Deep Sleep alone:
    battery autonomy is identical to email-OFF.  This is the "perfectly
    quiet sensor" case the user asked for.
    """
    try:
        psave_code = int(psave_code)
    except Exception:
        psave_code = 0
    if psave_code == 0:
        return 80.0            # Normal     — App + MyAmbience, BLE on
    if psave_code == 1:
        return 30.0            # Light Sleep — CPU sleeps, BLE stays
    # Deep Sleep: Stage 1 charge per wake / interval + idle current.
    try:
        n = max(2.5, float(interval_s))   # floor at WAKE_DUR_S so we don't blow up
    except Exception:
        n = 60.0
    # Stage 1 — ALWAYS — silent measure + 4 s BLE broadcast.
    stage1_charge_per_wake = WAKE_DUR_S * WAKE_PEAK_MA      # 4 s × 80 mA
    idle = DEEP_SLEEP_IDLE_MA if idle_ma is None else idle_ma
    base_ma = stage1_charge_per_wake / n + idle
    # Stage 2 — CONDITIONAL — only when an alert event actually fires.
    # Amortise the extra charge of one Stage-2 burst over 24 h × alerts/day.
    stage2_ma = 0.0
    if email_awake:
        try:
            apd = max(0.0, float(alerts_per_day))
        except Exception:
            apd = 0.0
        if apd > 0.0:
            stage2_charge_per_event_mas = STAGE2_DUR_S * STAGE2_AVG_MA   # mA·s
            stage2_charge_per_day_mas   = stage2_charge_per_event_mas * apd
            stage2_ma = stage2_charge_per_day_mas / 86400.0
    return max(0.05, base_ma + stage2_ma)

def estimate_runtime_h(capacity_mah, battery_type, psave_code,
                       interval_s=60, email_awake=False,
                       alerts_per_day=0.0, idle_ma=None):
    """Return estimated runtime in hours.

    Two current sources are summed:
      - active load (ESP32 wake / sleep duty cycle for the chosen mode,
        plus optional Stage-2 alert bursts under SMART-WAKE)
      - battery self-discharge (constant drain even with no load)

    Without the second term the DS model predicts multi-year runtimes
    at hour-scale intervals, which is unphysical because Li-ion cells
    actually lose ~5 % per month doing nothing.

    email_awake + alerts_per_day are forwarded to avg_current_for_mode.
    Only change the result when psave_code == 2 (Deep Sleep).
    """
    try:
        cap = float(capacity_mah)
        if cap <= 0: return 0.0
        eff = BATTERY_TYPES.get(battery_type, 0.65)
        load_ma = avg_current_for_mode(psave_code, interval_s,
                                       email_awake, alerts_per_day, idle_ma)
        sd_rate = SELF_DISCHARGE_PER_MONTH.get(battery_type, 0.05)
        # Self-discharge as constant mA = (cap × monthly_rate) / hours-per-month
        sd_ma  = (cap * sd_rate) / (30.0 * 24.0)
        total  = load_ma + sd_ma
        if total <= 0: return 0.0
        return (cap * eff) / total
    except Exception:
        return 0.0

def format_runtime_h(hours):
    """Render hours as '~3d 5h' or '~12h' for the UI."""
    try:
        if hours <= 0: return "—"
        if hours < 1:
            mins = int(hours * 60)
            return f"~{mins} min"
        if hours < 48:
            return f"~{hours:.1f}h"
        days = int(hours // 24)
        rem  = int(hours % 24)
        return f"~{days}d {rem}h" if rem else f"~{days}d"
    except Exception:
        return "—"

# ---- Themes ---------------------------------------------------
DARK = {
    "name":      "dark",
    "bg":        "#0a0b0f",
    "panel":     "#111318",
    "card":      "#161920",
    "card2":     "#1c2028",
    "border":    "#22262f",
    "border2":   "#2e3340",
    "accent":    "#4ade80",
    "accent2":   "#22c55e",
    "accentd":   "#14532d",
    "blue":      "#60a5fa",
    "blued":     "#1e3a5f",
    "red":       "#f87171",
    "redd":      "#450a0a",
    "amber":     "#fbbf24",
    "amberd":    "#451a03",
    "text":      "#f0f2f8",
    "sub":       "#6b7280",
    "sub2":      "#9ca3af",
    "logbg":     "#080a0e",
    "logfg":     "#4ade80",
    "plot_bg":   "#080a0e",
    "plot_face": "#0d0f15",
    "grid":      "#1c2028",
    "spine":     "#22262f",
    "warn":      "#fbbf24",
    "esp_chip":  "#1a2030",
    "esp_pin":   "#2a3545",
}
LIGHT = {
    "name":      "light",
    "bg":        "#f4f6fa",
    "panel":     "#ffffff",
    "card":      "#ffffff",
    "card2":     "#eef1f6",
    "border":    "#d8dde5",
    "border2":   "#c5ccd6",
    "accent":    "#16a34a",
    "accent2":   "#15803d",
    "accentd":   "#dcfce7",
    "blue":      "#2563eb",
    "blued":     "#dbeafe",
    "red":       "#dc2626",
    "redd":      "#fee2e2",
    "amber":     "#d97706",
    "amberd":    "#fef3c7",
    "text":      "#0f172a",
    "sub":       "#64748b",
    "sub2":      "#475569",
    "logbg":     "#f8fafc",
    "logfg":     "#15803d",
    "plot_bg":   "#ffffff",
    "plot_face": "#f8fafc",
    "grid":      "#e2e8f0",
    "spine":     "#cbd5e1",
    "warn":      "#d97706",
    "esp_chip":  "#e8eef5",
    "esp_pin":   "#aab4c2",
}
T = dict(DARK)

def init_theme(theme_name):
    src = LIGHT if theme_name == "light" else DARK
    T.clear(); T.update(src)

def apply_ttk_styles(root):
    style = ttk.Style(root)
    try: style.theme_use("clam")
    except Exception: pass
    style.configure("TCombobox",
                    fieldbackground=T["card"], background=T["card"],
                    foreground=T["text"], arrowcolor=T["text"],
                    bordercolor=T["card"], lightcolor=T["card"],
                    darkcolor=T["card"], borderwidth=0,
                    relief="flat", padding=4)
    style.map("TCombobox",
              fieldbackground=[("readonly", T["card"]), ("focus", T["card"])],
              background=[("active", T["card2"])],
              foreground=[("readonly", T["text"])])
    root.option_add("*TCombobox*Listbox.background", T["card"])
    root.option_add("*TCombobox*Listbox.foreground", T["text"])
    root.option_add("*TCombobox*Listbox.selectBackground", T["accent"])
    root.option_add("*TCombobox*Listbox.selectForeground", "#000000")
    style.configure("Vertical.TScrollbar",
                    background=T["card2"], troughcolor=T["panel"],
                    arrowcolor=T["text"], borderwidth=0)

# Fonts
FONT_FAMILY      = "SF Pro Display" if IS_MAC else "Segoe UI"
FONT_MONO_FAMILY = "Menlo" if IS_MAC else "Consolas"
FONT_UI   = (FONT_FAMILY, 12)
FONT_BOLD = (FONT_FAMILY, 12, "bold")
FONT_SM   = (FONT_FAMILY, 11)
FONT_XS   = (FONT_FAMILY, 10)
FONT_MONO = (FONT_MONO_FAMILY, 11)
BTN_PADY  = 12 if IS_MAC else 9
BTN_PADX  = 18 if IS_MAC else 14

# ---------------------------------------------------------------
#  SETTINGS
# ---------------------------------------------------------------
DEFAULTS = {
    "theme": "dark",
    "auto_connect": True,
    "onedrive_folder": "",
    "cloud_provider": "OneDrive",
    "auto_download": True,
    "auto_sync": True,
    "record_interval": 10,
    "alert_soil_low_enabled": True,  "alert_soil_low":  20.0,
    "alert_soil_high_enabled": False, "alert_soil_high": 90.0,
    "alert_temp_low_enabled": True,  "alert_temp_low":  16.0,
    "alert_temp_high_enabled": True, "alert_temp_high": 35.0,
    "alert_hum_low_enabled":  True,  "alert_hum_low":   30.0,
    "alert_hum_high_enabled": True,  "alert_hum_high":  70.0,
    "alert_sound": True,
    "device_labels": {},
    "target_names": list(TARGET_NAMES),
    "device_intervals": {},
    "auto_record_macs": {},
    "pending_custom_names": {},
    # Deep Sleep assignments — plates known to be sleeping.
    # {mac: {"started_at": ISO, "interval": int, "filename": str, "label": str}}
    "deep_sleep_assignments": {},
    # v3.10.2: email/Wi-Fi/SMTP creds for hardware-side alerts
    "email_alerts_enabled": False,
    # SMART-WAKE (firmware v3.3.7_email_v2): expected alert events per day
    # — feeds the wizard's autonomy estimate.  0 = quiet sensor (autonomy
    # identical to e-mail OFF); >0 amortises one Stage-2 burst per event.
    "alerts_per_day": 1.0,
    "wifi_ssid":   "",
    "wifi_pass":   "",
    "email_from":  "",
    "email_to":    "",
    "smtp_user":   "",
    "smtp_pass":   "",
    "smtp_host":   "",
    "smtp_port":   465,
    "email_test_status": "none",   # none | saved | ok | fail
    "email_last_test":   "",
    # v3.13.7: visibility of log tabs.
    "show_program_log":   True,
    "show_broadcast_log": True,
    # v3.13.14: persist broadcast data to a local CSV so the graph
    # survives program restarts and accumulates the entire DS history
    # without needing to wake the plate.
    "save_broadcast_csv": True,
    # Max points to load back into the in-memory graph on startup.
    # The CSV file itself keeps everything (uncapped).
    "broadcast_csv_max_load": 1000,
    # v3.16.31: number of board slots to render in the sidebar (0..8).
    # Empty slots show a placeholder card so the UI demonstrates the
    # multi-node capacity even with one physical board.  0 disables.
    "max_boards": 4,
    # v3.16.31: Wi-Fi / SMTP configuration mode.
    #  "unified"    — single Wi-Fi+SMTP profile in Settings, pushed to all boards
    #  "individual" — each board has its own profile, set via per-device popup
    "wifi_mode": "unified",
    # v3.16.31: per-device Wi-Fi/SMTP overrides used when wifi_mode == "individual".
    # {mac: {"wifi_ssid":..., "wifi_pass":..., "email_from":..., "email_to":..., "smtp_user":..., "smtp_pass":..., "smtp_host":..., "smtp_port":...}}
    "device_email_configs": {},
}

def load_settings():
    d = dict(DEFAULTS)
    try:
        if os.path.exists(SETTINGS_FILE):
            with open(SETTINGS_FILE) as f:
                d.update(json.load(f))
    except Exception:
        pass
    return d

# Detailed debug log — written to ~/esp32_monitor_debug.log on every dbg() call.
import logging as _py_logging
_DEBUG_LOG_PATH = os.path.expanduser("~/esp32_monitor_debug.log")
_dbg_logger = _py_logging.getLogger("esp32_debug")
_dbg_logger.setLevel(_py_logging.DEBUG)
try:
    if not _dbg_logger.handlers:
        h = _py_logging.FileHandler(_DEBUG_LOG_PATH, mode="a", encoding="utf-8")
        h.setFormatter(_py_logging.Formatter(
            "%(asctime)s.%(msecs)03d  %(message)s",
            datefmt="%H:%M:%S"))
        _dbg_logger.addHandler(h)
except Exception:
    pass

def dbg(msg):
    try: _dbg_logger.debug(msg)
    except Exception: pass

dbg("=" * 60)
dbg("ESP32 Monitor session start (v3.10.2 — email alerts enabled)")
dbg("=" * 60)


def save_settings(s):
    try:
        with open(SETTINGS_FILE, "w") as f:
            json.dump(s, f, indent=2)
    except Exception:
        pass

def has_internet():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        s.settimeout(3); s.connect(("8.8.8.8", 53)); s.close()
        return True
    except Exception:
        return False


# ---------------------------------------------------------------
#  WIDGET HELPERS
# ---------------------------------------------------------------
def mkframe(parent, bg=None, **kw):
    return tk.Frame(parent, bg=bg or T["bg"], **kw)

def mklabel(parent, text="", fg=None, font=None, bg=None, **kw):
    return tk.Label(parent, text=text,
                    fg=fg or T["text"], font=font or FONT_UI,
                    bg=bg or T["bg"], **kw)

def _blend_color(hex_color, factor=0.10, towards="#ffffff"):
    """Blend hex_color with towards by factor.  Used for hover brighten."""
    try:
        c1 = hex_color.lstrip("#")
        c2 = towards.lstrip("#")
        if len(c1) == 3: c1 = "".join(ch * 2 for ch in c1)
        if len(c2) == 3: c2 = "".join(ch * 2 for ch in c2)
        r1, g1, b1 = int(c1[0:2], 16), int(c1[2:4], 16), int(c1[4:6], 16)
        r2, g2, b2 = int(c2[0:2], 16), int(c2[2:4], 16), int(c2[4:6], 16)
        r = int(r1 + (r2 - r1) * factor)
        g = int(g1 + (g2 - g1) * factor)
        b = int(b1 + (b2 - b1) * factor)
        return f"#{r:02x}{g:02x}{b:02x}"
    except Exception:
        return hex_color


# ===============================================================
#  ANIMATOR  (v3.16.11)
# ===============================================================
# Tiny Tk-friendly animation helper.  All callbacks scheduled via
# root.after() so the UI thread stays responsive.  Each animation is
# keyed by (widget_id, kind) so re-triggering cancels the previous one
# instead of fighting it.
#
# Public API (singleton-style — one instance lives on root):
#   anim.tween_number(label, new_val, suffix="", fg=None, dur_ms=350)
#   anim.crossfade_color(widget, attr, target_color, dur_ms=300)
#   anim.flash_bg(widget, flash_color, return_color, dur_ms=400)
#   anim.pulse(widget, attr, color_lo, color_hi, period_ms=900)
#   anim.stop_pulse(widget, attr)
# ---------------------------------------------------------------

def _hex_to_rgb(h):
    h = h.lstrip("#")
    if len(h) == 3: h = "".join(c * 2 for c in h)
    try:
        return (int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16))
    except Exception:
        return (0, 0, 0)

def _rgb_to_hex(rgb):
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(v))) for v in rgb)

def _lerp_color(c1, c2, t):
    r1, g1, b1 = _hex_to_rgb(c1)
    r2, g2, b2 = _hex_to_rgb(c2)
    return _rgb_to_hex((r1 + (r2 - r1) * t,
                       g1 + (g2 - g1) * t,
                       b1 + (b2 - b1) * t))

def _ease_out_cubic(t):
    return 1 - pow(1 - t, 3)

def _ease_in_out_sine(t):
    import math
    return 0.5 - 0.5 * math.cos(math.pi * t)


class Animator:
    """Centralised UI animation scheduler.  ~60 FPS frame rate."""
    FRAME_MS = 16

    def __init__(self, root):
        self.root = root
        self._active = {}   # key -> after_id (so we can cancel)
        self._number_state = {}  # key -> last animated float (for chaining)
        self._pulses = {}   # widget+attr -> dict(state)

    # ----- key helpers -----
    @staticmethod
    def _wkey(w, kind):
        try:
            return (str(w), kind)
        except Exception:
            return (id(w), kind)

    def _cancel(self, key):
        aid = self._active.pop(key, None)
        if aid is not None:
            try: self.root.after_cancel(aid)
            except Exception: pass

    def _schedule(self, key, fn):
        try:
            aid = self.root.after(self.FRAME_MS, fn)
            self._active[key] = aid
        except Exception:
            pass

    # ----- tween_number -----
    def tween_number(self, label, new_val, suffix="", fg=None,
                     dur_ms=350, prefix=""):
        """Smoothly transition the label text from its previous numeric
        value to `new_val` over `dur_ms` ms.  Falls back to instant set if
        previous value is unknown."""
        if label is None or new_val is None:
            return
        try:
            key = self._wkey(label, "num")
            old = self._number_state.get(key)
            if old is None:
                # First update — set instantly and remember.
                txt = f"{prefix}{new_val:.1f}{suffix}"
                if fg is not None:
                    try: label.configure(text=txt, fg=fg)
                    except Exception: pass
                else:
                    try: label.configure(text=txt)
                    except Exception: pass
                self._number_state[key] = float(new_val)
                return
            self._cancel(key)
            start = time.time()
            old_v = float(old); new_v = float(new_val)
            dur_s = dur_ms / 1000.0

            def step():
                t = min(1.0, (time.time() - start) / dur_s)
                e = _ease_out_cubic(t)
                cur = old_v + (new_v - old_v) * e
                try:
                    txt = f"{prefix}{cur:.1f}{suffix}"
                    if fg is not None:
                        label.configure(text=txt, fg=fg)
                    else:
                        label.configure(text=txt)
                except Exception:
                    self._active.pop(key, None)
                    return
                if t < 1.0:
                    self._schedule(key, step)
                else:
                    self._active.pop(key, None)
                    self._number_state[key] = new_v
            self._schedule(key, step)
        except Exception:
            try: label.configure(text=f"{prefix}{new_val:.1f}{suffix}")
            except Exception: pass

    # ----- crossfade_color -----
    def crossfade_color(self, widget, attr, target_color, dur_ms=300):
        """Animate widget[attr] from its current colour to target_color."""
        if widget is None or not target_color: return
        try:
            current = widget.cget(attr)
            if not current or current == target_color:
                try: widget.configure(**{attr: target_color})
                except Exception: pass
                return
            key = self._wkey(widget, f"cf:{attr}")
            self._cancel(key)
            start = time.time()
            dur_s = dur_ms / 1000.0
            src = current

            def step():
                t = min(1.0, (time.time() - start) / dur_s)
                e = _ease_out_cubic(t)
                col = _lerp_color(src, target_color, e)
                try:
                    widget.configure(**{attr: col})
                except Exception:
                    self._active.pop(key, None)
                    return
                if t < 1.0:
                    self._schedule(key, step)
                else:
                    self._active.pop(key, None)
            self._schedule(key, step)
        except Exception:
            try: widget.configure(**{attr: target_color})
            except Exception: pass

    # ----- flash_bg -----
    def flash_bg(self, widget, flash_color, return_color, dur_ms=500):
        """Quickly fade widget bg to flash_color, then back to return_color."""
        if widget is None: return
        key = self._wkey(widget, "flash:bg")
        self._cancel(key)
        start = time.time()
        dur_s = dur_ms / 1000.0

        def step():
            t = min(1.0, (time.time() - start) / dur_s)
            # 0..0.3 fade in, 0.3..1.0 fade back
            if t < 0.3:
                e = t / 0.3
                col = _lerp_color(return_color, flash_color, e)
            else:
                e = (t - 0.3) / 0.7
                col = _lerp_color(flash_color, return_color, _ease_out_cubic(e))
            try: widget.configure(bg=col)
            except Exception:
                self._active.pop(key, None); return
            if t < 1.0:
                self._schedule(key, step)
            else:
                self._active.pop(key, None)
                try: widget.configure(bg=return_color)
                except Exception: pass
        self._schedule(key, step)

    # ----- pulse (continuous) -----
    def pulse(self, widget, attr, color_lo, color_hi, period_ms=900):
        """Continuously oscillate widget[attr] between color_lo and color_hi."""
        if widget is None: return
        key = self._wkey(widget, f"pulse:{attr}")
        self._cancel(key)
        start = time.time()

        def step():
            try:
                # check widget still exists
                if not widget.winfo_exists():
                    self._active.pop(key, None); return
            except Exception:
                self._active.pop(key, None); return
            elapsed_ms = (time.time() - start) * 1000.0
            phase = (elapsed_ms % period_ms) / period_ms  # 0..1
            t = _ease_in_out_sine(phase if phase <= 0.5 else 1 - phase) * 2
            col = _lerp_color(color_lo, color_hi, t)
            try: widget.configure(**{attr: col})
            except Exception:
                self._active.pop(key, None); return
            self._schedule(key, step)
        self._pulses[key] = {"running": True}
        self._schedule(key, step)

    def stop_pulse(self, widget, attr, settle_color=None):
        key = self._wkey(widget, f"pulse:{attr}")
        self._cancel(key)
        self._pulses.pop(key, None)
        if settle_color is not None:
            try: widget.configure(**{attr: settle_color})
            except Exception: pass


# ===============================================================
#  ANIMATED NUMBER WIDGET — per-digit (v3.16.14)
# ===============================================================
# Canvas-based number display with Apple-style PER-DIGIT slide.
#  - Each character occupies a fixed pixel slot.  Right-aligned so the
#    decimal point and integer part keep their X coordinates between
#    updates ("42.5" → "42.6" only the "6" slot animates).
#  - Characters that did NOT change between old/new are drawn ONCE
#    with the "static" tag and never repainted.  Only changed slots
#    are animated → it really looks like a digital odometer.
#  - Each changed digit: old char slides down out of view, new char
#    falls in from above with a soft glow halo that decays ~650 ms.
#  - tk.Label-compatible: .configure(text=, fg=, bg=) drop-in.
import tkinter.font as _tkfont

class AnimatedNumber(tk.Canvas):
    SLIDE_DUR    = 0.45   # seconds for slot animation
    GLOW_DECAY   = 0.65
    GLOW_PEAK    = 0.70
    GLOW_SETTLE  = 0.28

    def __init__(self, parent, width=90, height=32, font=None,
                 fg="#ffffff", bg=None, anchor="center", direction="down"):
        if bg is None:
            bg = parent.cget("bg") if hasattr(parent, "cget") else T["card"]
        super().__init__(parent, width=width, height=height, bg=bg,
                         highlightthickness=0, bd=0, takefocus=0)
        self._w_px   = width
        self._h_px   = height
        self._font   = font or ("Helvetica", 14, "bold")
        self._fg     = fg
        self._bg     = bg
        self._dir    = 1 if direction == "down" else -1
        self._text   = ""
        self._anim_after = None
        self._anim_phase = "idle"
        self._anim_start = 0.0
        self._anim_slots = []        # [(x, old_c, new_c), ...]

        # Measure the glyph slot width.  Numeric / mono fonts give a
        # stable measure; we add a tiny pad so dot vs digit kerning
        # never shifts neighbours.
        try:
            self._tkf      = _tkfont.Font(font=self._font)
            self._slot_w   = self._tkf.measure("0") + 1
        except Exception:
            size = self._font[1] if isinstance(self._font, tuple) else 14
            self._tkf      = None
            self._slot_w   = max(8, int(size * 0.66))

    # ----- tk.Label-compatible -----
    def configure(self, **kw):
        text = kw.pop("text", None)
        fg   = kw.pop("fg",   kw.pop("foreground", None))
        bg   = kw.pop("bg",   None)
        if bg:
            self._bg = bg
            try: super().configure(bg=bg)
            except Exception: pass
        if text is None and fg is None and not kw:
            return
        if text is None: text = self._text
        if fg   is None: fg   = self._fg
        self._set_value(text, fg)
        if kw:
            try: super().configure(**kw)
            except Exception: pass
    config = configure

    def cget(self, opt):
        if opt == "text":              return self._text
        if opt in ("fg", "foreground"): return self._fg
        return super().cget(opt)

    # ----- internals -----
    def _cancel_anim(self):
        if self._anim_after is not None:
            try: self.after_cancel(self._anim_after)
            except Exception: pass
            self._anim_after = None

    def _slot_x(self, idx, total):
        """X-coord (center) of the slot at logical position idx,
        given total number of slots, right-aligned to the right edge."""
        right = self._w_px - 4
        return right - (total - 1 - idx) * self._slot_w - self._slot_w // 2

    def _draw_glow_char(self, x, y, c, fg, glow_alpha, tag="anim"):
        """Draw character `c` at (x, y) with a soft glow halo."""
        if c == ' ':
            return
        if glow_alpha > 0:
            for radius, factor in [(2, 0.50), (1, 0.85)]:
                col = _lerp_color(self._bg, fg, glow_alpha * factor)
                for dx in range(-radius, radius + 1):
                    for dy in range(-radius, radius + 1):
                        if dx == 0 and dy == 0: continue
                        self.create_text(x + dx, y + dy, text=c, fill=col,
                                         font=self._font, anchor="center",
                                         tag=tag)
        self.create_text(x, y, text=c, fill=fg, font=self._font,
                         anchor="center", tag=tag)

    def _redraw_static_color(self):
        """Re-render static chars with the current fg colour."""
        self.delete("static")
        if not self._text:
            return
        n = len(self._text)
        cy = self._h_px // 2
        for i, c in enumerate(self._text):
            if c == ' ': continue
            x = self._slot_x(i, n)
            self.create_text(x, cy, text=c, fill=self._fg,
                             font=self._font, anchor="center",
                             tag="static")

    def _set_value(self, new_text, fg):
        new_text = str(new_text)
        old_text = self._text
        if new_text == old_text and fg == self._fg:
            return
        # ---- colour-only change ----
        if new_text == old_text:
            self._fg = fg
            self._redraw_static_color()
            return
        # ---- value change ----
        self._fg = fg
        max_len = max(len(new_text), len(old_text))
        old_pad = old_text.rjust(max_len)
        new_pad = new_text.rjust(max_len)
        self._text = new_text

        # Wipe everything and rebuild static layer.
        self._cancel_anim()
        self.delete("all")
        cy = self._h_px // 2
        anim_slots = []
        for i in range(max_len):
            x = self._slot_x(i, max_len)
            oc = old_pad[i]
            nc = new_pad[i]
            if oc == nc:
                if nc != ' ':
                    self.create_text(x, cy, text=nc, fill=fg,
                                     font=self._font, anchor="center",
                                     tag="static")
            else:
                anim_slots.append((x, oc, nc))
        self._anim_slots = anim_slots
        if not anim_slots:
            return
        self._anim_phase = "slide"
        self._anim_start = time.time()
        self._slide_step(fg)

    def _slide_step(self, fg):
        if self._anim_phase != "slide":
            return
        elapsed = time.time() - self._anim_start
        t = min(1.0, elapsed / self.SLIDE_DUR)
        e = _ease_out_cubic(t)
        d = self._dir
        h = self._h_px
        cy = h // 2
        glow = self.GLOW_PEAK * (1 - abs(t - 0.4) * 1.2)
        if glow < 0: glow = 0

        self.delete("anim")
        for x, oc, nc in self._anim_slots:
            old_y = cy + int(e * h * 0.9) * d
            new_y = cy - int((1 - e) * h * 0.9) * d
            if oc != ' ':
                old_col = _lerp_color(fg, self._bg, e)
                self.create_text(x, old_y, text=oc, fill=old_col,
                                 font=self._font, anchor="center", tag="anim")
            self._draw_glow_char(x, new_y, nc, fg, glow, tag="anim")

        if t < 1.0:
            self._anim_after = self.after(16, lambda: self._slide_step(fg))
        else:
            # Slide done — go into glow-fade phase.
            self._anim_phase = "glow"
            self._anim_start = time.time()
            self._glow_step(fg)

    def _glow_step(self, fg):
        if self._anim_phase != "glow":
            return
        elapsed = time.time() - self._anim_start
        t = min(1.0, elapsed / self.GLOW_DECAY)
        alpha = self.GLOW_SETTLE * (1 - _ease_out_cubic(t))
        cy = self._h_px // 2

        self.delete("anim")
        for x, _, nc in self._anim_slots:
            self._draw_glow_char(x, cy, nc, fg, alpha, tag="anim")

        if t < 1.0:
            self._anim_after = self.after(16, lambda: self._glow_step(fg))
        else:
            # Settle: promote animated slots to static so future
            # value changes can compare against them cheaply.
            self._anim_phase = "idle"
            self._anim_after = None
            self.delete("anim")
            for x, _, nc in self._anim_slots:
                if nc != ' ':
                    self.create_text(x, cy, text=nc, fill=fg,
                                     font=self._font, anchor="center",
                                     tag="static")
            self._anim_slots = []


# ===============================================================
#  THRESHOLD GAUGE BAR (v3.16.15)
# ===============================================================
# Horizontal "flask"-style gauge under each big T/H/S value.
#  - Dark track behind = full visible range (e.g. 0..50°C, 0..100%)
#  - Yellow band in the middle = the configured normal range
#    (low_threshold .. high_threshold for the metric)
#  - Filled rectangle from the left edge to the current value
#    position — coloured GREEN when the current value lies inside
#    the yellow band, RED when it falls outside.
#  - Crisp white dot marker pinned to the current value position.
#  - Smooth ease-out animation when the value changes (~600 ms).
class ThresholdBar(tk.Canvas):
    ANIM_DUR = 0.60  # seconds for fill to slide to new value

    def __init__(self, parent, width=180, height=14,
                 vmin=0.0, vmax=100.0, low=None, high=None,
                 bg=None,
                 track_color=None,
                 normal_color="#f59e0b",   # amber/yellow
                 ok_color="#22c55e",       # green
                 bad_color="#ef4444",      # red
                 marker_color="#ffffff"):
        if bg is None:
            bg = parent.cget("bg") if hasattr(parent, "cget") else T["card"]
        super().__init__(parent, width=width, height=height,
                         bg=bg, highlightthickness=0, bd=0, takefocus=0)
        self._w_px = width
        self._h_px = height
        self._bg   = bg
        self._track_color = track_color or T.get("card2", "#202020")
        self._normal = normal_color
        self._ok     = ok_color
        self._bad    = bad_color
        self._marker = marker_color
        self._vmin = float(vmin)
        self._vmax = float(vmax)
        self._low  = low
        self._high = high
        self._cur_value     = None  # latest target
        self._display_value = None  # what is rendered right now
        self._anim_after    = None
        self._render()

    # ----- configuration -----
    def set_range(self, vmin, vmax):
        self._vmin, self._vmax = float(vmin), float(vmax)
        self._render()

    def set_thresholds(self, low, high):
        """Yellow band low/high.  None = disabled."""
        self._low  = low
        self._high = high
        self._render()

    def set_value(self, value, animate=True):
        """Push a new current value.  Pass None to clear."""
        if value is None:
            self._cur_value = None
            self._display_value = None
            self._cancel_anim()
            self._render()
            return
        target = max(self._vmin, min(self._vmax, float(value)))
        self._cur_value = target
        if not animate or self._display_value is None:
            self._display_value = target
            self._render()
            return
        # Animate from display value to target.
        self._cancel_anim()
        start_v = self._display_value
        start_t = time.time()
        dur = self.ANIM_DUR

        def step():
            t = min(1.0, (time.time() - start_t) / dur)
            e = _ease_out_cubic(t)
            self._display_value = start_v + (target - start_v) * e
            self._render()
            if t < 1.0:
                self._anim_after = self.after(16, step)
            else:
                self._anim_after = None
                self._display_value = target
        self._anim_after = self.after(16, step)

    def _cancel_anim(self):
        if self._anim_after is not None:
            try: self.after_cancel(self._anim_after)
            except Exception: pass
            self._anim_after = None

    # ----- rendering -----
    def _val_to_x(self, v):
        rng = self._vmax - self._vmin
        if rng <= 0: return 2
        ratio = (v - self._vmin) / rng
        ratio = max(0.0, min(1.0, ratio))
        return int(2 + ratio * (self._w_px - 4))

    def _draw_round(self, x1, y1, x2, y2, r, fill, outline=""):
        if x2 - x1 <= 1 or y2 - y1 <= 1:
            return
        r = min(r, (x2 - x1) // 2, (y2 - y1) // 2)
        if r < 1:
            self.create_rectangle(x1, y1, x2, y2, fill=fill, outline=outline)
            return
        pts = make_rounded_rect_points(x1, y1, x2, y2, r)
        self.create_polygon(pts, smooth=True, fill=fill, outline=outline)

    def _render(self):
        try: self.delete("all")
        except Exception: return
        w = self._w_px
        h = self._h_px
        r = h // 2

        # 1. Background track (full range).
        self._draw_round(2, 2, w - 2, h - 2, r, fill=self._track_color)

        # 2. Yellow normal band, if configured.
        if self._low is not None and self._high is not None \
                and self._low < self._high:
            xl = self._val_to_x(self._low)
            xh = self._val_to_x(self._high)
            if xh - xl > 1:
                self._draw_round(xl, 3, xh, h - 3,
                                 max(1, r - 1),
                                 fill=self._normal)

        # 3. Filled current-value bar.
        if self._display_value is not None:
            v = self._display_value
            xv = self._val_to_x(v)
            in_band = (self._low  is None or v >= self._low) and \
                      (self._high is None or v <= self._high)
            fill = self._ok if in_band else self._bad
            if xv > 3:
                self._draw_round(2, 2, xv, h - 2, r, fill=fill)
            # 4. White marker dot pinned to the current position.
            dot_r = max(2, (h - 6) // 2)
            self.create_oval(xv - dot_r, h // 2 - dot_r,
                             xv + dot_r, h // 2 + dot_r,
                             fill=self._marker, outline="")


# ===============================================================
#  VERTICAL THERMOMETER (v3.16.16)
# ===============================================================
# Apple Health-style mini glass thermometer.
#  - Slim vertical glass tube + bulb at the bottom.
#  - Five colour zones — blue (critical low) / yellow (warning low) /
#    green (ideal, between user's thresholds) / orange (warning high) /
#    red (critical high).  The mercury fill takes the colour of the
#    zone the *current* value falls into.
#  - Tick marks on the right side at quarters of the visible range.
#  - The user's low/high thresholds are drawn as small green dashes on
#    the left side ("ideal band" markers).
#  - Smooth ease-out animation when the value changes — the mercury
#    "fills up" or "drains" to the new level over ~650 ms.
class VerticalThermometer(tk.Canvas):
    ZONE_BLUE    = "#3b82f6"
    ZONE_YELLOW  = "#fbbf24"
    ZONE_GREEN   = "#22c55e"
    ZONE_ORANGE  = "#f97316"
    ZONE_RED     = "#ef4444"

    TUBE_W      = 14    # tube inner width
    BULB_R      = 12    # bulb radius
    PAD_TOP     = 8
    PAD_BOTTOM  = 4
    ANIM_DUR    = 0.65  # seconds for mercury to slide to new level

    def __init__(self, parent, width=44, height=130,
                 vmin=0.0, vmax=100.0, low=None, high=None,
                 bg=None, glass="#475569"):
        if bg is None:
            bg = parent.cget("bg") if hasattr(parent, "cget") else T["card"]
        super().__init__(parent, width=width, height=height,
                         bg=bg, highlightthickness=0, bd=0, takefocus=0)
        self._w_px = width
        self._h_px = height
        self._bg   = bg
        self._glass = glass
        self._vmin = float(vmin)
        self._vmax = float(vmax)
        self._low  = low
        self._high = high
        self._cur_value     = None
        self._display_value = None
        self._anim_after    = None
        self._render()

    # ----- public API -----
    def set_range(self, vmin, vmax):
        self._vmin, self._vmax = float(vmin), float(vmax)
        self._render()

    def set_thresholds(self, low, high):
        self._low  = low
        self._high = high
        self._render()

    def set_value(self, value, animate=True):
        if value is None:
            self._cur_value = None
            self._display_value = None
            self._cancel_anim()
            self._render()
            return
        target = max(self._vmin, min(self._vmax, float(value)))
        self._cur_value = target
        if not animate or self._display_value is None:
            self._display_value = target
            self._render()
            return
        self._cancel_anim()
        start_v = self._display_value
        start_t = time.time()

        def step():
            t = min(1.0, (time.time() - start_t) / self.ANIM_DUR)
            e = _ease_out_cubic(t)
            self._display_value = start_v + (target - start_v) * e
            self._render()
            if t < 1.0:
                self._anim_after = self.after(16, step)
            else:
                self._anim_after = None
                self._display_value = target
        self._anim_after = self.after(16, step)

    # ----- internals -----
    def _cancel_anim(self):
        if self._anim_after is not None:
            try: self.after_cancel(self._anim_after)
            except Exception: pass
            self._anim_after = None

    def _geometry(self):
        """Return useful canvas-space coordinates."""
        cx = self._w_px // 2
        bulb_cy   = self._h_px - self.BULB_R - self.PAD_BOTTOM
        bulb_top  = bulb_cy - self.BULB_R
        tube_top  = self.PAD_TOP
        tube_left  = cx - self.TUBE_W // 2
        tube_right = cx + self.TUBE_W // 2
        tube_height = bulb_top - tube_top
        return (cx, bulb_cy, bulb_top, tube_top,
                tube_left, tube_right, tube_height)

    def _val_to_y(self, v):
        (_, _, bulb_top, tube_top, _, _, tube_height) = self._geometry()
        rng = self._vmax - self._vmin
        if rng <= 0:
            return bulb_top
        ratio = (v - self._vmin) / rng
        ratio = max(0.0, min(1.0, ratio))
        return bulb_top - ratio * tube_height

    def _zone_color(self, v):
        """Pick mercury colour by where v sits vs user's thresholds."""
        if self._low is None or self._high is None or self._low >= self._high:
            # Fallback: 5 equal bands across full range.
            rng = self._vmax - self._vmin
            if rng <= 0: return self.ZONE_GREEN
            ratio = max(0.0, min(1.0, (v - self._vmin) / rng))
            idx = min(4, int(ratio * 5))
            return [self.ZONE_BLUE, self.ZONE_YELLOW, self.ZONE_GREEN,
                    self.ZONE_ORANGE, self.ZONE_RED][idx]
        # Warning buffers — 15% of the ideal band, min 0.5 unit.
        band = self._high - self._low
        buf  = max(0.5, band * 0.15)
        if v < self._low - buf:   return self.ZONE_BLUE
        if v < self._low:         return self.ZONE_YELLOW
        if v <= self._high:       return self.ZONE_GREEN
        if v <= self._high + buf: return self.ZONE_ORANGE
        return self.ZONE_RED

    def _render(self):
        try: self.delete("all")
        except Exception: return
        (cx, bulb_cy, bulb_top, tube_top,
         tube_left, tube_right, tube_height) = self._geometry()

        # ---- 1. Glass tube body (rounded cap on top) ----
        cap_r = self.TUBE_W // 2
        # Top hemisphere
        self.create_oval(tube_left, tube_top - cap_r,
                         tube_right, tube_top + cap_r,
                         fill=self._bg, outline=self._glass, width=1)
        # Tube rectangle (covers the bottom half of the cap so it joins)
        self.create_rectangle(tube_left + 1, tube_top,
                              tube_right - 1, bulb_top + 2,
                              fill=self._bg, outline="")
        # Side walls of tube
        self.create_line(tube_left, tube_top, tube_left, bulb_top + 2,
                         fill=self._glass, width=1)
        self.create_line(tube_right, tube_top, tube_right, bulb_top + 2,
                         fill=self._glass, width=1)

        # ---- 2. Bulb ----
        self.create_oval(cx - self.BULB_R, bulb_cy - self.BULB_R,
                         cx + self.BULB_R, bulb_cy + self.BULB_R,
                         fill=self._bg, outline=self._glass, width=1)

        # ---- 3. Tick marks on the right side (5 ticks) ----
        for i in range(5):
            ty = tube_top + tube_height * i / 4
            length = 5 if (i == 0 or i == 4 or i == 2) else 3
            self.create_line(tube_right + 2, ty,
                             tube_right + 2 + length, ty,
                             fill=T.get("sub", "#888"), width=1)

        # ---- 4. User threshold markers — green dashes on the left ----
        if self._low is not None and self._high is not None \
                and self._low < self._high:
            for thr in (self._low, self._high):
                ty = self._val_to_y(thr)
                self.create_line(tube_left - 7, ty, tube_left - 2, ty,
                                 fill=self.ZONE_GREEN, width=2)

        # ---- 5. Mercury fill ----
        v = self._display_value
        if v is not None:
            color = self._zone_color(v)
            y_top = self._val_to_y(v)
            # Bulb is always full when there is any data — it's the
            # reservoir.  Inner padding so the glass outline shows.
            self.create_oval(cx - self.BULB_R + 2, bulb_cy - self.BULB_R + 2,
                             cx + self.BULB_R - 2, bulb_cy + self.BULB_R - 2,
                             fill=color, outline="")
            # Tube fill from bulb up to y_top (with rounded top cap if
            # mercury reached the very top of the tube)
            inner_left  = tube_left + 1
            inner_right = tube_right - 1
            if y_top < bulb_top + 2:
                # Vertical strip
                self.create_rectangle(inner_left, y_top,
                                      inner_right, bulb_top + 2,
                                      fill=color, outline="")
                # If mercury hits the very top, finish with a rounded cap
                if y_top - tube_top < 2:
                    self.create_oval(inner_left, tube_top - cap_r + 1,
                                     inner_right, tube_top + cap_r - 1,
                                     fill=color, outline="")


# ===============================================================
#  ZONE GAUGE (v3.16.17)
# ===============================================================
# Clean zonal indicator (no glass / no bulb / no outline) — a vertical
# pill-shaped filled bar showing the current value within the metric's
# allowed range.  Designed for at-a-glance interpretation:
#  - Status label on the LEFT (changes with zone): "Good", "Dry",
#    "Hot", etc.  Two lines stacked, large for the user-facing
#    zone, smaller hint below.
#  - Vertical bar in the middle — track + animated mercury fill.
#    Colour reflects which of the 5 zones the value falls into
#    (blue / yellow / green / orange / red).
#  - Tick numbers on the RIGHT — five evenly spaced ticks across the
#    full range (e.g. 0 / 25 / 50 / 75 / 100 for humidity).  When a
#    user-configured threshold (low / high) is close to a standard
#    tick, the tick is overridden with the green threshold value.
#    Otherwise the green threshold tick is inserted separately.
class ZoneGauge(tk.Canvas):
    # v3.16.21: symmetric escalation around the safe band.  Any
    # breach of the user threshold → at least orange.  Yellow is
    # removed — it sent a "mild" signal which conflicted with the
    # fact the user explicitly set this threshold as the limit.
    ZONE_GREEN     = "#22c55e"  # in safe band → good
    ZONE_ORANGE    = "#f97316"  # just outside  → notice
    ZONE_RED       = "#dc2626"  # clearly outside → warning
    ZONE_DEEP_RED  = "#7f1d1d"  # far outside    → critical
    ZONE_COLORS = [ZONE_DEEP_RED, ZONE_RED, ZONE_ORANGE,
                   ZONE_GREEN,
                   ZONE_ORANGE, ZONE_RED, ZONE_DEEP_RED]

    # Unambiguous status text per zone.  Labels on the bad side
    # NEVER use positive-sounding words ("Moist", "Humid") that the
    # user could read as "fine" — they all sound like warnings.
    DEFAULT_LABELS = {
        "temp":     ["Freezing",       "Too Cold",      "Slightly Cold",
                     "Ideal",
                     "Slightly Warm",  "Too Warm",      "Overheating"],
        "humidity": ["Bone Dry",       "Too Dry",       "Slightly Dry",
                     "Ideal",
                     "Slightly Humid", "Too Humid",     "Saturated"],
        "soil":     ["Bone Dry",       "Too Dry",       "Slightly Dry",
                     "Ideal",
                     "Slightly Wet",   "Too Wet",       "Waterlogged"],
    }

    ANIM_DUR  = 0.65
    BAR_WIDTH = 12   # inner mercury bar width
    PAD_TOP   = 8
    PAD_BOTTOM = 8

    def __init__(self, parent, width=120, height=140,
                 vmin=0.0, vmax=100.0, low=None, high=None,
                 kind="humidity", status_labels=None, bg=None):
        if bg is None:
            bg = parent.cget("bg") if hasattr(parent, "cget") else T["card"]
        super().__init__(parent, width=width, height=height,
                         bg=bg, highlightthickness=0, bd=0, takefocus=0)
        self._w_px = width
        self._h_px = height
        self._bg   = bg
        self._kind = kind
        self._labels = (status_labels
                        or self.DEFAULT_LABELS.get(kind,
                            self.DEFAULT_LABELS["humidity"]))
        self._vmin = float(vmin)
        self._vmax = float(vmax)
        self._low  = low
        self._high = high
        self._cur_value     = None
        self._display_value = None
        self._anim_after    = None
        self._render()

    # ----- public API -----
    def set_range(self, vmin, vmax):
        self._vmin, self._vmax = float(vmin), float(vmax)
        self._render()

    def set_thresholds(self, low, high):
        self._low  = low
        self._high = high
        self._render()

    def set_value(self, value, animate=True):
        if value is None:
            self._cur_value = None
            self._display_value = None
            self._cancel_anim()
            self._render()
            return
        target = max(self._vmin, min(self._vmax, float(value)))
        self._cur_value = target
        if not animate or self._display_value is None:
            self._display_value = target
            self._render()
            return
        self._cancel_anim()
        start_v = self._display_value
        start_t = time.time()

        def step():
            t = min(1.0, (time.time() - start_t) / self.ANIM_DUR)
            e = _ease_out_cubic(t)
            self._display_value = start_v + (target - start_v) * e
            self._render()
            if t < 1.0:
                self._anim_after = self.after(16, step)
            else:
                self._anim_after = None
                self._display_value = target
        self._anim_after = self.after(16, step)

    # ----- internals -----
    def _cancel_anim(self):
        if self._anim_after is not None:
            try: self.after_cancel(self._anim_after)
            except Exception: pass
            self._anim_after = None

    def _bar_coords(self):
        # Compact layout for narrower widget:
        # [status 0..58] [bar 60..72] [ticks 76..120]
        bar_left  = 60
        bar_right = bar_left + self.BAR_WIDTH
        bar_top    = self.PAD_TOP
        bar_bottom = self._h_px - self.PAD_BOTTOM
        return bar_left, bar_top, bar_right, bar_bottom

    def _val_to_y(self, v):
        _, bar_top, _, bar_bottom = self._bar_coords()
        rng = self._vmax - self._vmin
        if rng <= 0: return bar_bottom
        ratio = (v - self._vmin) / rng
        ratio = max(0.0, min(1.0, ratio))
        return bar_bottom - ratio * (bar_bottom - bar_top)

    def _zone_index(self, v):
        """0..6 zone for v.  Uses user low/high to anchor the bands.
        v3.16.21 calibration:
          - band = high − low
          - b1 = max(0.3, band × 5%)   → "slightly off"
          - b2 = max(1.0, band × 20%)  → "noticeably off"
          - Anything farther than b2 from the safe band is critical.

        Zones (index → meaning):
          0 = critical low      (v < low − b2)
          1 = clearly too low   (low − b2 ≤ v < low − b1)
          2 = slightly low      (low − b1 ≤ v < low)
          3 = ideal             (low ≤ v ≤ high)
          4 = slightly high     (high < v ≤ high + b1)
          5 = clearly too high  (high + b1 < v ≤ high + b2)
          6 = critical high     (v > high + b2)
        """
        if self._low is None or self._high is None or self._low >= self._high:
            rng = self._vmax - self._vmin
            if rng <= 0: return 3
            ratio = max(0.0, min(1.0, (v - self._vmin) / rng))
            return min(6, int(ratio * 7))
        band = self._high - self._low
        b1 = max(0.3, band * 0.05)
        b2 = max(1.0, band * 0.20)
        if v < self._low  - b2:  return 0   # critical low
        if v < self._low  - b1:  return 1   # clearly too low
        if v < self._low:        return 2   # slightly low
        if v <= self._high:      return 3   # ideal
        if v <= self._high + b1: return 4   # slightly high
        if v <= self._high + b2: return 5   # clearly too high
        return 6                              # critical high

    def _draw_round_rect(self, x1, y1, x2, y2, r, fill, outline=""):
        if x2 - x1 <= 1 or y2 - y1 <= 1:
            return
        r = min(r, (x2 - x1) // 2, (y2 - y1) // 2)
        if r < 1:
            self.create_rectangle(x1, y1, x2, y2, fill=fill, outline=outline)
            return
        pts = make_rounded_rect_points(x1, y1, x2, y2, r)
        self.create_polygon(pts, smooth=True, fill=fill, outline=outline)

    def _render(self):
        try: self.delete("all")
        except Exception: return
        bar_left, bar_top, bar_right, bar_bottom = self._bar_coords()
        bar_w = bar_right - bar_left
        r = bar_w // 2

        track_col = T.get("card2", "#262626")

        # ---- 1. Track (background pill) ----
        self._draw_round_rect(bar_left, bar_top,
                              bar_right, bar_bottom, r,
                              fill=track_col)

        # ---- 2. Mercury fill ----
        v = self._display_value
        if v is not None:
            y_top = self._val_to_y(v)
            color = self.ZONE_COLORS[self._zone_index(v)]
            # Fill from y_top to bar_bottom — but if y_top is very close to
            # bar_bottom we'd draw nothing.  Always draw at least a thin
            # bottom segment so the bar never looks empty when value sits
            # right at vmin.
            fill_top = min(y_top, bar_bottom - 2)
            self._draw_round_rect(bar_left, fill_top,
                                  bar_right, bar_bottom, r,
                                  fill=color)

        # ---- 3. Tick lines and value labels on the right side ----
        # 5 standard tick positions at 0/25/50/75/100% of range.
        tick_x0 = bar_right + 4
        tick_x1 = bar_right + 10
        label_x = bar_right + 14
        rng = self._vmax - self._vmin
        std_positions = []
        for i in range(5):
            tv = self._vmin + rng * i / 4
            ty = self._val_to_y(tv)
            std_positions.append((ty, tv))

        # Build threshold positions (low/high), draw in green.
        thr_positions = []
        if self._low is not None:
            thr_positions.append((self._val_to_y(self._low), self._low))
        if self._high is not None:
            thr_positions.append((self._val_to_y(self._high), self._high))

        # Standard ticks (gray) — skip any that are within 8 px of a
        # threshold tick (the threshold version takes precedence below).
        for ty, tv in std_positions:
            if any(abs(ty - thy) < 8 for thy, _ in thr_positions):
                continue
            self.create_line(tick_x0, ty, tick_x1, ty,
                             fill=T.get("sub", "#888"), width=1)
            self.create_text(label_x, ty,
                             text=f"{tv:.0f}",
                             anchor="w",
                             fill=T.get("sub2", "#aaaaaa"),
                             font=(FONT_FAMILY, 9))

        # Threshold ticks (green) — drawn second so they always show.
        for ty, tv in thr_positions:
            self.create_line(tick_x0 - 2, ty, tick_x1 + 1, ty,
                             fill=self.ZONE_GREEN, width=2)
            self.create_text(label_x, ty,
                             text=f"{tv:.0f}",
                             anchor="w",
                             fill=self.ZONE_GREEN,
                             font=(FONT_FAMILY, 9, "bold"))

        # ---- 4. Status text on the LEFT, vertically centered ----
        if v is not None:
            zone = self._zone_index(v)
            label = self._labels[zone] if zone < len(self._labels) else ""
            # Status colour matches the zone for stronger visual link.
            col = self.ZONE_COLORS[zone]
            self.create_text(bar_left - 6, self._h_px // 2,
                             text=label,
                             anchor="e",
                             justify="right",
                             fill=col,
                             font=(FONT_FAMILY, 10, "bold"))
        else:
            self.create_text(bar_left - 6, self._h_px // 2,
                             text="—",
                             anchor="e",
                             fill=T.get("sub", "#888"),
                             font=(FONT_FAMILY, 10))


def make_rounded_rect_points(x1, y1, x2, y2, r):
    """Return a list of points approximating a rounded rectangle.
    Used together with Canvas.create_polygon(smooth=True) to get
    actual rounded corners."""
    return [
        x1 + r, y1, x2 - r, y1, x2 - r, y1, x2, y1, x2, y1 + r,
        x2, y1 + r, x2, y2 - r, x2, y2 - r, x2, y2, x2 - r, y2,
        x2 - r, y2, x1 + r, y2, x1 + r, y2, x1, y2, x1, y2 - r,
        x1, y2 - r, x1, y1 + r, x1, y1 + r, x1, y1, x1 + r, y1,
    ]


class RoundButton(tk.Canvas):
    """v3.12.2: TRUE rounded-corner button drawn on a Canvas.
    Replaces the v3.12.1 tk.Label-as-button.

    - Background: rounded polygon via Canvas.create_polygon(smooth=True).
    - Foreground: text item centered on the canvas.
    - Click: <Button-1>/<ButtonRelease-1> with inside-check.
    - Hover: bg lightened ~10% on <Enter>; restored on <Leave>.
    - Methods: pack(), grid(), place(), configure(), winfo_*(), bind()
      all behave normally because RoundButton IS a Canvas.
    - .configure(bg=..., text=..., fg=...) is intercepted so dynamic
      re-coloring (e.g. self._cloud_btn.configure(text="Sync ...")) works.
    """

    def __init__(self, parent, text, command, bg, fg, hover_bg=None,
                 font=None, padx=14, pady=8, radius=10, width=None):
        self._text = text
        self._command = command
        self._bg = bg
        self._fg = fg
        self._hover_bg = hover_bg or _blend_color(bg, 0.12, "#ffffff")
        # v3.16.15: darker tint used while the button is pressed in.
        self._press_bg = _blend_color(bg, 0.22, "#000000")
        self._radius = radius
        self._padx = padx
        self._pady = pady
        self._font = font or FONT_SM
        self._is_pressed = False
        self._is_hovered = False
        self._last_in = 0.0
        # v3.16.15: smooth color animation state.
        self._current_color = bg
        self._anim_after    = None
        # Tiny inset (pixels) drawn during press for a 'click' feel.
        self._press_inset = 0

        # Compute pixel size from font + text + padding.
        try:
            import tkinter.font as _tkfont
            f = _tkfont.Font(font=self._font)
            tw = f.measure(text)
            th = f.metrics("linespace")
        except Exception:
            tw = max(40, len(text) * 7)
            th = 14
        if width is not None:
            try:
                # width here is approximate "char count" like tk.Label; convert.
                tw = max(tw, int(width) * 8)
            except Exception:
                pass
        cw = tw + 2 * padx
        ch = th + 2 * pady

        # Canvas: same bg as parent so corners look transparent.
        try:
            parent_bg = parent.cget("bg")
        except Exception:
            parent_bg = T.get("bg", "#0a0b0f")
        super().__init__(parent, width=cw, height=ch, bg=parent_bg,
                         highlightthickness=0, bd=0, cursor="hand2")
        self._cw = cw
        self._ch = ch

        # Draw initial state.
        self._poly_id = None
        self._text_id = None
        self._draw(self._bg)

        # Bindings.
        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.bind("<Button-1>", self._on_press)
        self.bind("<ButtonRelease-1>", self._on_release)
        if IS_MAC:
            self.bind("<Return>", lambda e: self._safe_call())
            self.bind("<Double-Button-1>", lambda e: self._safe_call())
        # v3.16.2: redraw on resize so pack(fill="x") actually stretches
        # the rounded-rectangle background to the parent's full width
        # instead of leaving a small island at the original computed size.
        self.bind("<Configure>", self._on_resize)

    def _on_resize(self, event):
        try:
            new_w = max(20, event.width)
            new_h = max(10, event.height)
            if new_w == self._cw and new_h == self._ch:
                return
            self._cw = new_w
            self._ch = new_h
            color = self._hover_bg if self._is_hovered else self._bg
            self._draw(color)
        except Exception:
            pass

    def _draw(self, fill_color):
        """v3.12.3: TRUE rounded corners via 4 pieslice arcs + 2 rectangles.
        v3.16.15: honours self._press_inset so a "pressed in" tactile
        effect is rendered by inset-drawing the rounded rect."""
        # Clear all canvas items.
        self.delete("all")
        r = max(1, int(self._radius))
        cw, ch = self._cw, self._ch
        ins = max(0, int(getattr(self, "_press_inset", 0)))
        # Cap r so it never exceeds half of the smaller dimension.
        r = min(r, (cw - 2 * ins) // 2, (ch - 2 * ins) // 2)
        d = 2 * r
        x0, y0 = ins, ins
        x1, y1 = cw - ins, ch - ins
        # 4 corner arcs (pieslice = filled quarter circle).
        # Top-left
        self.create_arc(x0, y0, x0 + d, y0 + d,
                        start=90, extent=90,
                        fill=fill_color, outline=fill_color,
                        style="pieslice")
        # Top-right
        self.create_arc(x1 - d, y0, x1, y0 + d,
                        start=0, extent=90,
                        fill=fill_color, outline=fill_color,
                        style="pieslice")
        # Bottom-left
        self.create_arc(x0, y1 - d, x0 + d, y1,
                        start=180, extent=90,
                        fill=fill_color, outline=fill_color,
                        style="pieslice")
        # Bottom-right
        self.create_arc(x1 - d, y1 - d, x1, y1,
                        start=270, extent=90,
                        fill=fill_color, outline=fill_color,
                        style="pieslice")
        # 2 rectangles to fill remaining inner area.
        # Horizontal strip (full width minus rounded corners).
        self.create_rectangle(x0 + r, y0, x1 - r, y1,
                              fill=fill_color, outline=fill_color)
        # Vertical strip (full height minus rounded corners).
        self.create_rectangle(x0, y0 + r, x1, y1 - r,
                              fill=fill_color, outline=fill_color)
        # Text on top.
        self._poly_id = None
        self._text_id = self.create_text(
            cw // 2, ch // 2, text=self._text,
            fill=self._fg, font=self._font)

    def _safe_call(self):
        try:
            if callable(self._command):
                self._command()
        except Exception:
            pass

    # v3.16.15: smooth colour transition helper.  Animates the current
    # fill color towards `target` over `dur_ms` ms using ease-out cubic.
    def _animate_to(self, target, dur_ms=140):
        if self._anim_after is not None:
            try: self.after_cancel(self._anim_after)
            except Exception: pass
            self._anim_after = None
        start_col = self._current_color
        start_t   = time.time()
        dur_s     = max(0.01, dur_ms / 1000.0)
        start_inset = self._press_inset
        target_inset = 2 if self._is_pressed else 0

        def step():
            try:
                elapsed = time.time() - start_t
                t = min(1.0, elapsed / dur_s)
                e = _ease_out_cubic(t)
                col = _lerp_color(start_col, target, e)
                inset = int(start_inset + (target_inset - start_inset) * e)
                self._current_color = col
                self._press_inset   = inset
                self._draw(col)
                if t < 1.0:
                    self._anim_after = self.after(16, step)
                else:
                    self._anim_after = None
                    self._current_color = target
                    self._press_inset   = target_inset
            except Exception:
                self._anim_after = None
        self._anim_after = self.after(16, step)

    def _on_enter(self, e=None):
        self._is_hovered = True
        try: self._last_in = time.time()
        except Exception: pass
        # Slightly longer (cushioned) hover-in feels more premium.
        self._animate_to(self._hover_bg, dur_ms=160)

    def _on_leave(self, e=None):
        self._is_hovered = False
        # Hover-out a touch quicker.
        self._animate_to(self._bg, dur_ms=180)

    def _on_press(self, e=None):
        self._is_pressed = True
        # Quick darker tint + inset for tactile "click" feel.
        self._animate_to(self._press_bg, dur_ms=70)

    def _on_release(self, e=None):
        was_pressed = self._is_pressed
        self._is_pressed = False
        try:
            inside = self._is_hovered
            if e is not None:
                inside = (0 <= e.x <= self._cw and 0 <= e.y <= self._ch)
        except Exception:
            inside = self._is_hovered
        try:
            recent = (time.time() - self._last_in) < 1.0
        except Exception:
            recent = False
        # Spring back to whichever resting state applies.
        target = self._hover_bg if self._is_hovered else self._bg
        self._animate_to(target, dur_ms=140)
        if was_pressed and (inside or self._is_hovered or recent):
            self._safe_call()

    def configure(self, cnf=None, **kw):
        # Intercept text/bg/fg so we can redraw.
        text = kw.pop("text", None)
        bg = kw.pop("bg", None)
        if bg is None:
            bg = kw.pop("background", None)
        fg = kw.pop("fg", None)
        if fg is None:
            fg = kw.pop("foreground", None)
        kw.pop("state", None)  # silently swallow state= like v3.12.1 did
        font = kw.pop("font", None)
        redraw = False
        if text is not None:
            self._text = text
            redraw = True
        if bg is not None:
            self._bg = bg
            self._hover_bg = _blend_color(bg, 0.12, "#ffffff")
            redraw = True
        if fg is not None:
            self._fg = fg
            redraw = True
        if font is not None:
            self._font = font
            redraw = True
        # Forward any leftover kw (e.g. cursor, width) to Canvas.
        if cnf or kw:
            try:
                super().configure(cnf or {}, **kw)
            except Exception:
                pass
        if redraw:
            self._draw(self._hover_bg if self._is_hovered else self._bg)

    config = configure

    def configure_state(self, **kw):
        # Drop-in for the v3.12.1 .configure_state (which silently swallowed
        # state=).  We just forward to .configure (which already strips state=).
        self.configure(**kw)


def mkbtn(parent, text, command, style="default", width=None,
          padx=None, pady=None, font=None):
    """v3.12.2: returns a Canvas-based RoundButton with TRUE rounded corners.
    Drop-in replacement for v3.12.1's tk.Label-as-button — same call sites,
    same .pack()/.grid()/.configure(text=...)/.configure(bg=...) work.
    """
    is_dark = T.get("name") != "light"
    palettes_dark = {
        "primary": (T["accent"], T["bg"]),
        "success": (T["accent"], T["bg"]),
        "danger":  (T["red"],    T["bg"]),
        "blue":    (T["blue"],   T["bg"]),
        "amber":   (T["amber"],  T["bg"]),
        "ghost":   (T["panel"],  T["text"]),
        "default": (T["card2"],  T["text"]),
    }
    palettes_light = {
        "primary": (T["accent"], "#ffffff"),
        "success": (T["accent"], "#ffffff"),
        "danger":  (T["red"],    "#ffffff"),
        "blue":    (T["blue"],   "#ffffff"),
        "amber":   (T["amber"],  "#ffffff"),
        "ghost":   (T["panel"],  T["text"]),
        "default": (T["card2"],  T["text"]),
    }
    palettes = palettes_dark if is_dark else palettes_light
    bg, fg = palettes.get(style, palettes["default"])
    px = padx if padx is not None else max(BTN_PADX, 12)
    py = pady if pady is not None else max(BTN_PADY, 7)
    return RoundButton(parent, text=text, command=command,
                       bg=bg, fg=fg,
                       font=font or FONT_SM,
                       padx=px, pady=py, radius=10, width=width)

def divider(parent, orient="h", color=None):
    c = color or T["border"]
    return tk.Frame(parent, bg=c, height=1) if orient == "h" \
        else tk.Frame(parent, bg=c, width=1)

def center_popup(popup, w, h, root):
    # v3.16.35_II: size the window to fit its content. On Windows the
    # requested w/h were often too small (DPI/font metrics), so buttons
    # like "Open CSV folder" got clipped and the user had to drag-resize.
    popup.update_idletasks()
    try:
        rw = popup.winfo_reqwidth()
        rh = popup.winfo_reqheight()
        w = max(w, rw + 30)
        h = max(h, rh + 30)
    except Exception:
        pass
    try:
        popup.minsize(w, h)
    except Exception:
        pass
    x = root.winfo_x() + (root.winfo_width()  - w) // 2
    y = root.winfo_y() + (root.winfo_height() - h) // 2
    popup.geometry(f"{w}x{h}+{x}+{y}")

def time_ago(epoch):
    if epoch is None: return "-"
    delta = int(time.time() - epoch)
    if delta < 5:    return "just now"
    if delta < 60:   return f"{delta} sec ago"
    if delta < 3600: return f"{delta // 60} min ago"
    return f"{delta // 3600} hr ago"


# ---------------------------------------------------------------
#  DEVICE STATE
# ---------------------------------------------------------------
class DeviceState:
    def __init__(self, address, name, color):
        self.address   = address
        self.name      = name
        self.label     = name
        self.color     = color
        self.room      = ""
        self.client    = None
        self.connected = False
        self.data_queue        = deque(maxlen=2000)
        self.last_data         = None
        self.temp = self.hum = self.soil = None
        self.esp_log_buffer      = []
        self.esp_log_downloading = False
        self.is_logging          = False
        self.csv_file            = None
        self.csv_writer          = None
        self.current_log_path    = None
        self.remote_interval     = None
        self.remote_psave        = None    # 0=Normal, 2=Deep Sleep
        self.time_synced         = False
        self.last_csv_write      = None
        self.spiffs_used         = None
        self.spiffs_total        = None
        # v3.16.5: track Wi-Fi / Email config state and last email send.
        self.wifi_configured     = False
        self.email_configured    = False
        self.last_email_ts       = None  # datetime of last successful email
        # Plate-driven Deep-Sleep countdown.  -1 = idle.  0..10 = active.
        self._ds_countdown       = -1
        # Status badge for card: connecting / connected / recording / ds_countdown / sleeping / ds_alive.
        self.status_badge        = "connecting"
        # v3.11.3: DS-cycle status broadcast cache (set by passive scan callback)
        self.ds_alive_temp       = None
        self.ds_alive_hum        = None
        self.ds_alive_soil       = None
        self.ds_alive_flags      = 0
        self.ds_alive_interval_min = 0
        self.ds_alive_last_seen  = None   # datetime
        # BLE command queue.
        self.ble_cmd_queue       = asyncio.Queue()
        self._cmd_worker_task    = None
        # v3.13.0: broadcast-only "ghost" device flag. When True, this device
        # has NO active BLE connection — it's just a virtual entry whose tab
        # is fed by 0xFFFF DS-broadcast data. Used to display DS plates in
        # the main tab/graph view alongside live-connected ones.
        self.broadcast_only      = False
        self._last_bcast_ts      = None  # for "Last broadcast Ns ago" label
        # v3.13.8: timestamp of last point appended to data_queue (for
        # the time-based throttle in _push_bcast). Different from
        # _last_bcast_ts which ticks on EVERY received packet.
        self._last_pt_ts         = 0
        # v3.13.13: track whether we've received at least one broadcast
        # in the CURRENT session. Until True, all values shown are stale
        # data from saved settings — we display "Awaiting first broadcast"
        # everywhere and don't blink, instead of pretending to know what
        # the plate is doing.
        self._has_first_bcast    = False

    @property
    def short_addr(self):
        # v3.10.1: clean 5 hex chars without colons
        if not self.address: return "?????"
        clean = self.address.replace(":", "").replace("-", "").upper()
        return clean[-5:]

    @property
    def display_label(self):
        # "S2 (5:AB:CD)" — name + last 5 of MAC for disambiguation.
        return f"{self.label} ({self.short_addr})"


# ---------------------------------------------------------------
#  ALERT MANAGER (terminal log + sound only, never email)
# ---------------------------------------------------------------
class AlertManager:
    def __init__(self, app):
        self.app = app
        self._last = {}

    def check(self, mac, temp, hum, soil):
        s   = self.app.settings
        dev = self.app.devices.get(mac)
        if not dev: return
        now = datetime.now()

        def should(key):
            last = self._last.get(mac, {}).get(key)
            if last is None or (now - last).total_seconds() > 300:
                self._last.setdefault(mac, {})[key] = now
                return True
            return False

        checks = [
            ("soil_low",  s.get("alert_soil_low_enabled"),
             soil is not None and soil < s.get("alert_soil_low", 20),
             f"{dev.label}: Soil LOW ({soil:.1f}%)" if soil is not None else ""),
            ("soil_high", s.get("alert_soil_high_enabled"),
             soil is not None and soil > s.get("alert_soil_high", 90),
             f"{dev.label}: Soil HIGH ({soil:.1f}%)" if soil is not None else ""),
            ("temp_low",  s.get("alert_temp_low_enabled"),
             temp is not None and temp < s.get("alert_temp_low", 16),
             f"{dev.label}: Temp LOW ({temp:.1f}C)" if temp is not None else ""),
            ("temp_high", s.get("alert_temp_high_enabled"),
             temp is not None and temp > s.get("alert_temp_high", 35),
             f"{dev.label}: Temp HIGH ({temp:.1f}C)" if temp is not None else ""),
            ("hum_low",   s.get("alert_hum_low_enabled"),
             hum is not None and hum < s.get("alert_hum_low", 30),
             f"{dev.label}: Humidity LOW ({hum:.1f}%)" if hum is not None else ""),
            ("hum_high",  s.get("alert_hum_high_enabled"),
             hum is not None and hum > s.get("alert_hum_high", 70),
             f"{dev.label}: Humidity HIGH ({hum:.1f}%)" if hum is not None else ""),
        ]
        for key, enabled, triggered, msg in checks:
            if enabled and triggered and should(key):
                self.app.root.after(0, lambda m=msg: self.app.log(f"[ALERT] {m}", "warn"))
                # v3.16.8: sound now defaults to ON if missing from settings,
                # not OFF — avoids silent alerts when user never explicitly
                # enabled the checkbox.
                if s.get("alert_sound", True):
                    self.app.root.after(0, self.app._beep)
                # Native OS toast (macOS Notification Center / Win toast).
                self.app.root.after(0, lambda t="ESP32 Alert", m=msg:
                    self.app._native_notify(t, m))
                # v3.16.8: in-app toast as primary notification — works even
                # if macOS denies notification permission to Python interpreter.
                self.app.root.after(0, lambda m=msg: self.app.toast.show(
                    f"⚠ {m}", "warn"))


# ---------------------------------------------------------------
#  TOAST
# ---------------------------------------------------------------
class ToastManager:
    def __init__(self, root):
        self.root     = root
        self._queue   = []
        self._showing = False

    def show(self, message, level="info"):
        colors = {
            "info": (T["card2"], T["blue"],   T["blued"]),
            "ok":   (T["card2"], T["accent"], T["accentd"]),
            "warn": (T["card2"], T["amber"],  T["amberd"]),
            "err":  (T["card2"], T["red"],    T["redd"]),
        }
        self._queue.append((message, *colors.get(level, colors["info"])))
        if not self._showing:
            self._next()

    def _next(self):
        if not self._queue:
            self._showing = False
            return
        self._showing = True
        msg, bg, fg, bar = self._queue.pop(0)
        try:
            w = tk.Toplevel(self.root)
            w.overrideredirect(True)
            w.attributes("-topmost", True)
            w.configure(bg=bg)
            sw = self.root.winfo_screenwidth()
            sh = self.root.winfo_screenheight()
            w.geometry(f"320x56+{sw - 336}+{sh - 80}")
            tk.Frame(w, bg=bar, width=4).pack(side="left", fill="y")
            body = tk.Frame(w, bg=bg)
            body.pack(side="left", fill="both", expand=True, padx=10, pady=8)
            tk.Label(body, text=msg, bg=bg, fg=fg, font=FONT_SM,
                     wraplength=280, justify="left").pack(anchor="w")
            w.after(3000, lambda: (w.destroy(), self._next()))
        except Exception:
            self._next()


# ---------------------------------------------------------------
#  RECORDING WIZARD (simplified per spec point 4)
# ---------------------------------------------------------------
class RecordingWizard:
    """Filename, alert thresholds, interval, power mode (Normal/Deep Sleep)."""
    def __init__(self, app, mac, on_done=None):
        self.app, self.mac, self.on_done = app, mac, on_done
        self.dev = app.devices.get(mac)
        if not self.dev: return
        # v3.10.5: guard against opening the wizard twice for one board
        if not hasattr(app, "_open_wizards"): app._open_wizards = {}
        existing = app._open_wizards.get(mac)
        if existing is not None:
            try:
                if existing.pop.winfo_exists():
                    existing.pop.lift()
                    existing.pop.focus_force()
                    return
            except Exception: pass
        app._open_wizards[mac] = self
        self._build()

    def _build(self):
        dev = self.dev
        pop = tk.Toplevel(self.app.root)
        self.pop = pop
        pop.title("Recording")
        pop.configure(bg=T["bg"])
        pop.grab_set()
        # v3.16.9: window made resizable + larger by default so substrate
        # presets and all 6 alert thresholds (incl. Soil) fit on screen.
        pop.resizable(True, True)
        center_popup(pop, 600, 720, self.app.root)
        pop.minsize(560, 540)

        hdr = tk.Frame(pop, bg=T["panel"]); hdr.pack(fill="x")
        tk.Frame(hdr, bg=dev.color, width=5).pack(side="left", fill="y")
        tk.Label(hdr, text=f"  {dev.label} ({dev.short_addr}) - Recording",
                 bg=T["panel"], fg=T["text"],
                 font=(FONT_FAMILY, 13, "bold"), pady=12).pack(side="left")

        body = tk.Frame(pop, bg=T["bg"])
        body.pack(fill="both", expand=True, padx=16, pady=10)

        # Status banner
        if dev.is_logging:
            sb_bg, sb_fg = T["accentd"], T["accent"]
            fname = os.path.basename(dev.current_log_path) if dev.current_log_path else "recording..."
            iv_label = next((l for l, v in INTERVAL_OPTIONS if v == dev.remote_interval),
                            f"{dev.remote_interval}s" if dev.remote_interval else "")
            stxt = f"Currently recording  -  {fname}"
            iv_txt2 = f"  Saving every {iv_label}" if iv_label else ""
        else:
            sb_bg, sb_fg = T["card2"], T["sub2"]
            stxt = "Not recording"; iv_txt2 = ""
        sb = tk.Frame(body, bg=sb_bg); sb.pack(fill="x", pady=(0, 10))
        tk.Label(sb, text=stxt, bg=sb_bg, fg=sb_fg,
                 font=(FONT_FAMILY, 11, "bold"),
                 pady=7, padx=12, anchor="w").pack(fill="x")
        if iv_txt2:
            tk.Label(sb, text=iv_txt2, bg=sb_bg, fg=sb_fg,
                     font=FONT_XS, padx=12, anchor="w").pack(fill="x", pady=(0, 5))

        def section(txt):
            tk.Label(body, text=txt, bg=T["bg"], fg=T["accent"],
                     font=(FONT_FAMILY, 8, "bold")).pack(anchor="w", pady=(8, 2))
            divider(body, "h", T["border"]).pack(fill="x")

        # Live-edit row when already recording
        if dev.is_logging:
            stop_row = tk.Frame(body, bg=T["bg"]); stop_row.pack(fill="x", pady=(6, 2))
            mkbtn(stop_row, "Stop Recording",
                  self._action_stop, style="danger", pady=BTN_PADY).pack(side="left")
            mkbtn(stop_row, "Save changes",
                  self._action_apply_live, style="success",
                  pady=BTN_PADY, width=18).pack(side="left", padx=(8, 0))
            tk.Label(body,
                text="Recording is active. Change interval / power / alerts and "
                     "press 'Save changes' to update without stopping the file.",
                bg=T["bg"], fg=T["sub2"], font=FONT_XS,
                wraplength=540, justify="left", anchor="w").pack(fill="x", pady=(4, 6))

        # Settings
        section("SETTINGS")
        s = self.app.settings
        saved_iv = s.get("device_intervals", {}).get(self.mac, s.get("record_interval", 10))
        self._iv_var = tk.StringVar(
            value=next((l for l, v in INTERVAL_OPTIONS if v == saved_iv), "10 sec"))

        sf = tk.Frame(body, bg=T["bg"]); sf.pack(fill="x", pady=(4, 0))

        # v3.10.1: Filename — two modes now: New file / Continue existing
        self._mode_var = tk.StringVar(value="new")  # "new" or "continue"
        self._fname_var = tk.StringVar(value="")
        self._continue_path_var = tk.StringVar(value="")
        mode_row = tk.Frame(sf, bg=T["bg"]); mode_row.pack(fill="x", pady=(0, 4))
        tk.Label(mode_row, text="Recording mode:", bg=T["bg"],
                 fg=T["sub2"], font=FONT_SM).pack(side="left")
        rb_new = tk.Radiobutton(mode_row, text="New file", variable=self._mode_var,
                                value="new", bg=T["bg"], fg=T["text"],
                                selectcolor=T["card2"], activebackground=T["bg"],
                                font=FONT_SM)
        rb_new.pack(side="left", padx=(8, 4))
        rb_cont = tk.Radiobutton(mode_row, text="Continue existing", variable=self._mode_var,
                                 value="continue", bg=T["bg"], fg=T["text"],
                                 selectcolor=T["card2"], activebackground=T["bg"],
                                 font=FONT_SM)
        rb_cont.pack(side="left", padx=(2, 0))

        # Row for new file name
        fname_row = tk.Frame(sf, bg=T["bg"]); fname_row.pack(fill="x", pady=(2, 4))
        tk.Label(fname_row, text="    New file name:", bg=T["bg"],
                 fg=T["sub2"], font=FONT_SM).pack(side="left")
        fe = tk.Entry(fname_row, textvariable=self._fname_var,
                      font=FONT_SM, bg=T["card2"], fg=T["text"],
                      insertbackground=T["text"], relief="flat", width=22,
                      highlightthickness=1, highlightbackground=T["border"],
                      highlightcolor=T["accent"], bd=0)
        fe.pack(side="left", padx=(8, 4))
        tk.Label(fname_row, text=".csv", bg=T["bg"], fg=T["sub"], font=FONT_SM).pack(side="left")
        tk.Label(fname_row, text="  (empty = auto)", bg=T["bg"], fg=T["sub"],
                 font=FONT_XS).pack(side="left", padx=(6, 0))

        # Row for continue file
        cont_row = tk.Frame(sf, bg=T["bg"]); cont_row.pack(fill="x", pady=(0, 6))
        tk.Label(cont_row, text="    Continue file:", bg=T["bg"],
                 fg=T["sub2"], font=FONT_SM).pack(side="left")
        ce = tk.Entry(cont_row, textvariable=self._continue_path_var,
                      font=FONT_SM, bg=T["card2"], fg=T["text"],
                      insertbackground=T["text"], relief="flat", width=30,
                      highlightthickness=1, highlightbackground=T["border"],
                      highlightcolor=T["accent"], bd=0)
        ce.pack(side="left", padx=(8, 4))
        def _browse_continue():
            from tkinter import filedialog
            base = self.app.settings.get("onedrive_folder", "") or os.path.expanduser("~")
            log_dir = os.path.join(base, "LOG") if os.path.isdir(os.path.join(base, "LOG")) else base
            path = filedialog.askopenfilename(
                title="Select existing CSV to continue",
                initialdir=log_dir,
                filetypes=[("CSV files", "*.csv"), ("All files", "*.*")])
            if path:
                self._continue_path_var.set(path)
                self._mode_var.set("continue")
        tk.Button(cont_row, text="Browse...", command=_browse_continue,
                  bg=T["card2"], fg=T["text"], font=FONT_XS,
                  relief="flat", padx=8).pack(side="left", padx=4)

        # Interval / Power
        top_opts = tk.Frame(sf, bg=T["bg"]); top_opts.pack(fill="x", pady=(0, 6))
        tk.Label(top_opts, text="Record every:", bg=T["bg"],
                 fg=T["sub2"], font=FONT_SM).pack(side="left")
        cb = ttk.Combobox(top_opts, textvariable=self._iv_var,
                          values=[l for l, _ in INTERVAL_OPTIONS],
                          state="readonly", font=FONT_SM, width=10)
        cb.pack(side="left", padx=(8, 14))
        tk.Label(top_opts, text="Power:", bg=T["bg"],
                 fg=T["sub2"], font=FONT_SM).pack(side="left")
        psv = dev.remote_psave or 0
        # v3.15.0: three power modes — Normal / Light Sleep / Deep Sleep.
        # Light Sleep keeps Sensirion buffer alive for MyAmbience while
        # saving power vs full Normal.
        if psv == 2:
            ps_label = "Deep Sleep"
        elif psv == 1:
            ps_label = "Light Sleep"
        else:
            ps_label = "Normal"
        self._psave_var = tk.StringVar(value=ps_label)
        ps_cb = ttk.Combobox(top_opts, textvariable=self._psave_var,
                             values=["Normal",
                                     "Light Sleep",
                                     "Deep Sleep"],
                             state="readonly", font=FONT_SM, width=28)
        ps_cb.pack(side="left", padx=(6, 14))

        # SMART-WAKE checkbox + alerts-per-day input + dynamic warning.
        # Firmware v3.3.7_email_v2 splits the DS-wake into two stages:
        # Stage 1 (always) is identical to email-OFF baseline; Stage 2
        # only fires when a threshold is crossed AND the per-channel
        # 5-min cooldown has elapsed (cooldowns persist across DS via
        # RTC_DATA_ATTR).  Autonomy with SMART-WAKE ON therefore equals
        # email-OFF baseline when alerts_per_day == 0, and degrades
        # only proportionally to the actual alert event rate — so the
        # cost the user sees is realistic, not the worst case.
        email_row = tk.Frame(sf, bg=T["bg"]); email_row.pack(fill="x", pady=(2, 2))
        self._email_var = tk.BooleanVar(
            value=bool(self.app.settings.get("email_alerts_enabled", False)))
        em_chk = tk.Checkbutton(email_row,
            text="Enable e-mail alerts (SMART-WAKE — drain only when alerts fire)",
            variable=self._email_var,
            bg=T["bg"], fg=T["text"],
            selectcolor=T["card2"], activebackground=T["bg"],
            font=FONT_SM, anchor="w", cursor="hand2",
            command=lambda: _on_psave_change())
        em_chk.pack(anchor="w")
        # SMART-WAKE: expected alerts-per-day input drives the battery
        # autonomy estimate.  0 = quiet sensor (autonomy == email OFF).
        # Reasonable plant-monitoring defaults: 1 alert/day during dry
        # spells, 0/day during the rest of the season.
        apd_row = tk.Frame(email_row, bg=T["bg"]); apd_row.pack(anchor="w", padx=24, pady=(2, 0))
        tk.Label(apd_row, text="Expected alerts per day:",
                 bg=T["bg"], fg=T["sub2"], font=FONT_XS
                 ).pack(side="left")
        self._alerts_per_day_var = tk.DoubleVar(
            value=float(self.app.settings.get("alerts_per_day", 1.0)))
        apd_sp = tk.Spinbox(apd_row, from_=0, to=288, increment=1,
                            textvariable=self._alerts_per_day_var,
                            width=5, font=FONT_XS,
                            bg=T["card2"], fg=T["text"],
                            buttonbackground=T["border"], relief="flat",
                            highlightthickness=1,
                            highlightbackground=T["border"], bd=0,
                            command=lambda: _on_psave_change())
        apd_sp.pack(side="left", padx=(6, 4))
        tk.Label(apd_row,
                 text="(0 = quiet sensor, autonomy unchanged vs e-mail OFF; "
                      "max 288 = once per cooldown for 24h)",
                 bg=T["bg"], fg=T["sub"], font=FONT_XS
                 ).pack(side="left")
        try: apd_sp.bind("<KeyRelease>", lambda e: _on_psave_change())
        except Exception: pass
        self._email_note_lbl = tk.Label(email_row, text="",
            bg=T["bg"], fg=T["sub"], font=FONT_XS,
            wraplength=560, justify="left", anchor="w")
        self._email_note_lbl.pack(anchor="w", padx=24, pady=(2, 0))

        # SMART-WAKE: floor DS interval at 5 s (firmware baseline) regardless
        # of whether emails are on — Stage 1 is identical to email-OFF and
        # Stage 2 only fires on actual alert events.  No more 5-min forced
        # minimum that v1 needed for the full-Normal Wi-Fi window.
        def _on_psave_change(_e=None):
            try:
                ps = self._psave_var.get()
                is_ds    = ps.startswith("Deep Sleep")
                email_on = bool(self._email_var.get())
                cur_iv = next((v for l, v in INTERVAL_OPTIONS if l == self._iv_var.get()), 10)
                # SMART-WAKE: only the plain DS floor remains (5 s); email-on
                # no longer forces a 5-min interval.
                if is_ds:
                    min_iv = 5
                else:
                    min_iv = 1
                if cur_iv < min_iv:
                    label_min = next((l for l, v in INTERVAL_OPTIONS if v == min_iv),
                                     f"{min_iv}s")
                    self._iv_var.set(label_min)
                    try:
                        self.app.toast.show(
                            f"Interval auto-raised to {label_min} for selected mode",
                            "warn")
                    except Exception: pass
                allowed = [(l, v) for l, v in INTERVAL_OPTIONS if v >= min_iv]
                cb["values"] = [l for l, _ in allowed]
                # Build dynamic SMART-WAKE warning text with autonomy delta.
                iv_v = next((v for l, v in INTERVAL_OPTIONS if l == self._iv_var.get()), 10)
                if is_ds and email_on:
                    try:
                        cap   = int(self._bat_cap_var.get()) if hasattr(self, "_bat_cap_var") else 2000
                        btype = (self._bat_type_var.get()
                                 if hasattr(self, "_bat_type_var")
                                 else "Li-ion powerbank (USB 5V)")
                    except Exception:
                        cap, btype = 2000, "Li-ion powerbank (USB 5V)"
                    try:
                        apd = float(self._alerts_per_day_var.get())
                    except Exception:
                        apd = 1.0
                    if apd < 0: apd = 0.0
                    try: idle = BOARD_IDLE.get(self._board_var.get(), DEEP_SLEEP_IDLE_DEVKIT)
                    except Exception: idle = DEEP_SLEEP_IDLE_DEVKIT
                    h_off = estimate_runtime_h(cap, btype, 2, iv_v,
                                               email_awake=False, idle_ma=idle)
                    h_on  = estimate_runtime_h(cap, btype, 2, iv_v,
                                               email_awake=True,
                                               alerts_per_day=apd, idle_ma=idle)
                    ma_off = avg_current_for_mode(2, iv_v, email_awake=False, idle_ma=idle)
                    ma_on  = avg_current_for_mode(2, iv_v, email_awake=True,
                                                  alerts_per_day=apd, idle_ma=idle)
                    delta_pct = ((ma_on - ma_off) / max(0.01, ma_off)) * 100.0
                    if apd <= 0:
                        # Identical drain to email-OFF — show as info, not warning.
                        note = (
                            "✓ SMART-WAKE quiet-sensor scenario: 0 alerts/day → "
                            f"drain {ma_on:.1f} mA (identical to e-mail OFF).  "
                            f"Autonomy {format_runtime_h(h_on)}.  "
                            "Stage-1 silent wake every interval, "
                            "Stage-2 (Wi-Fi) only fires on threshold crossing."
                        )
                        try: self._email_note_lbl.configure(text=note, fg=T["accent"])
                        except Exception:
                            self._email_note_lbl.configure(text=note, fg="#338855")
                    else:
                        note = (
                            f"⚠ SMART-WAKE @ {apd:g} alert{'s' if apd != 1 else ''}/day: "
                            f"+{delta_pct:.1f}% drain "
                            f"({ma_off:.1f} → {ma_on:.1f} mA avg).  "
                            f"Autonomy {format_runtime_h(h_off)} → {format_runtime_h(h_on)}.  "
                            "5-min per-channel cooldown caps re-fires."
                        )
                        # Yellow/amber if small impact, red if heavy.
                        col = T["sub2"] if delta_pct < 25 else T.get("red", "#cc3344")
                        try: self._email_note_lbl.configure(text=note, fg=col)
                        except Exception:
                            self._email_note_lbl.configure(text=note, fg="#cc3344")
                elif email_on and not is_ds:
                    self._email_note_lbl.configure(
                        text="ℹ Emails fire on threshold via Wi-Fi (Normal mode unaffected).",
                        fg=T["sub"])
                else:
                    self._email_note_lbl.configure(text="")
            except Exception: pass
        ps_cb.bind("<<ComboboxSelected>>", _on_psave_change)
        try:
            cb.bind("<<ComboboxSelected>>", _on_psave_change)
        except Exception: pass
        try: _on_psave_change()
        except Exception: pass

        # v3.16.18: thresholds / preset / alert channels live in the
        # dedicated "Measurement Parameters" dialog now.  The Recording
        # wizard only handles recording-specific options (filename,
        # interval, power mode).  Empty alert-vars dict so _save_settings
        # has nothing to do here.
        self._alert_vars = {}

        # v3.16.24: battery capacity + type + estimated runtime label.
        # Whole section is gated by a top-level "Running on battery /
        # powerbank" checkbox.  Unchecked means wall adapter — no
        # runtime estimate is meaningful, no indicator shown in card.
        bat_section = tk.Frame(sf, bg=T["bg"])
        bat_section.pack(fill="x", pady=(8, 4))

        header_row = tk.Frame(bat_section, bg=T["bg"])
        header_row.pack(fill="x", pady=(0, 4))
        tk.Label(header_row, text="POWER SOURCE",
                 bg=T["bg"], fg=T["accent"],
                 font=(FONT_FAMILY, 8, "bold")
                 ).pack(side="left")
        self._bat_enabled_var = tk.BooleanVar(
            value=bool(self.app.settings.get("battery_enabled", True)))
        tk.Checkbutton(header_row,
                       text="Running on battery / powerbank",
                       variable=self._bat_enabled_var,
                       bg=T["bg"], fg=T["text"],
                       selectcolor=T["accentd"], activebackground=T["bg"],
                       font=FONT_SM, cursor="hand2"
                       ).pack(side="left", padx=(12, 0))
        tk.Label(header_row,
                 text="(uncheck if powered from wall adapter)",
                 bg=T["bg"], fg=T["sub"], font=FONT_XS
                 ).pack(side="left", padx=(8, 0))

        # Container that holds the inputs — gets shown/hidden by checkbox.
        bat_body = tk.Frame(bat_section, bg=T["bg"])
        bat_body.pack(fill="x")

        bat_row = tk.Frame(bat_body, bg=T["bg"])
        bat_row.pack(fill="x")
        tk.Label(bat_row, text="Capacity:",
                 bg=T["bg"], fg=T["sub2"], font=FONT_SM
                 ).pack(side="left")
        self._bat_cap_var = tk.IntVar(
            value=int(self.app.settings.get("battery_capacity_mah", 10000)))
        bat_cap_sp = tk.Spinbox(bat_row, from_=500, to=100000, increment=500,
                                textvariable=self._bat_cap_var,
                                width=8, font=FONT_SM,
                                bg=T["card2"], fg=T["text"],
                                buttonbackground=T["border"], relief="flat",
                                highlightthickness=1,
                                highlightbackground=T["border"], bd=0)
        bat_cap_sp.pack(side="left", padx=(8, 4))
        tk.Label(bat_row, text="mAh", bg=T["bg"], fg=T["sub"], font=FONT_XS
                 ).pack(side="left")

        tk.Label(bat_row, text="    Type:",
                 bg=T["bg"], fg=T["sub2"], font=FONT_SM
                 ).pack(side="left")
        self._bat_type_var = tk.StringVar(
            value=self.app.settings.get(
                "battery_type", "Li-ion powerbank (USB 5V)"))
        bat_type_cb = ttk.Combobox(bat_row, textvariable=self._bat_type_var,
                                   values=list(BATTERY_TYPES.keys()),
                                   state="readonly", font=FONT_SM, width=28)
        bat_type_cb.pack(side="left", padx=(8, 0))

        # v3.16.35_II: výber dosky — určuje meraný Deep Sleep prúd pre odhad výdrže.
        board_row = tk.Frame(bat_body, bg=T["bg"])
        board_row.pack(fill="x", pady=(6, 0))
        tk.Label(board_row, text="Doska:", bg=T["bg"], fg=T["sub2"], font=FONT_SM
                 ).pack(side="left")
        _nm = str(getattr(self.dev, "name", "") or "").upper().strip()
        _def_board = "ESP32 Universal Node" if _nm in ("S2","S3","S4","S5","S6") else "ESP32 DevKitC V4"
        self._board_var = tk.StringVar(
            value=self.app.settings.get("board_type", _def_board))
        board_cb = ttk.Combobox(board_row, textvariable=self._board_var,
                                values=list(BOARD_IDLE.keys()),
                                state="readonly", font=FONT_SM, width=22)
        board_cb.pack(side="left", padx=(8, 0))
        tk.Label(board_row, text="(meraný prúd v Deep Sleep)",
                 bg=T["bg"], fg=T["sub"], font=FONT_XS).pack(side="left", padx=(8, 0))

        # Estimated runtime display.
        est_row = tk.Frame(bat_body, bg=T["bg"])
        est_row.pack(fill="x", pady=(6, 0))
        tk.Label(est_row, text="Estimated runtime:",
                 bg=T["bg"], fg=T["sub2"], font=FONT_SM
                 ).pack(side="left")
        self._bat_est_lbl = tk.Label(est_row, text="—",
                                     bg=T["bg"], fg=T["accent"],
                                     font=(FONT_MONO_FAMILY, 13, "bold"))
        self._bat_est_lbl.pack(side="left", padx=(8, 4))
        tk.Label(est_row,
                 text="  (approximate, based on average current for the "
                      "selected power mode)",
                 bg=T["bg"], fg=T["sub"], font=FONT_XS,
                 wraplength=420, justify="left"
                 ).pack(side="left")

        # Recompute estimate whenever capacity / type / mode / interval
        # changes.  v3.16.24-fix: Deep Sleep runtime depends on the
        # measurement interval (rare wakes → less current), so the
        # interval combobox now also triggers a recompute.
        def _update_estimate(*_):
            try:
                cap   = float(self._bat_cap_var.get() or 0)
                btype = self._bat_type_var.get()
                pcode = self._psave_code()
                iv_s  = next((v for l, v in INTERVAL_OPTIONS
                              if l == self._iv_var.get()), 60)
                # SMART-WAKE: factor email_awake + alerts_per_day into the
                # autonomy estimate so the headline number on the wizard
                # tracks the dynamic warning text below the checkbox.
                em_on = False
                apd   = 0.0
                try: em_on = bool(self._email_var.get())
                except Exception: pass
                try: apd = float(self._alerts_per_day_var.get())
                except Exception: pass
                if apd < 0: apd = 0.0
                idle  = BOARD_IDLE.get(self._board_var.get(), DEEP_SLEEP_IDLE_DEVKIT)
                if idle is None:
                    # výber "Iné" — bez nameraného prúdu odhad neuvádzame
                    self._bat_est_lbl.configure(text="—")
                    return
                hrs   = estimate_runtime_h(cap, btype, pcode, iv_s,
                                           email_awake=em_on,
                                           alerts_per_day=apd, idle_ma=idle)
                self._bat_est_lbl.configure(text=format_runtime_h(hrs))
            except Exception:
                pass
        self._update_bat_estimate = _update_estimate
        bat_type_cb.bind("<<ComboboxSelected>>", _update_estimate)
        board_cb.bind("<<ComboboxSelected>>", _update_estimate, add="+")
        bat_cap_sp.configure(command=_update_estimate)
        cb.bind("<<ComboboxSelected>>", _update_estimate, add="+")
        # Run estimate now and on every power-mode change.
        try: _update_estimate()
        except Exception: pass
        # Chain into the existing _on_psave_change so changing mode
        # also refreshes the estimate.
        _orig_psave_handler = _on_psave_change
        def _on_psave_change_v2(_e=None):
            _orig_psave_handler(_e)
            _update_estimate()
        ps_cb.bind("<<ComboboxSelected>>", _on_psave_change_v2)

        # Show/hide whole input area based on the enable checkbox.
        def _toggle_bat_body(*_):
            try:
                if self._bat_enabled_var.get():
                    bat_body.pack(fill="x")
                    _update_estimate()
                else:
                    bat_body.pack_forget()
            except Exception: pass
        self._bat_enabled_var.trace_add("write", _toggle_bat_body)
        _toggle_bat_body()

        # Friendly pointer to the Measurement Parameters dialog.
        hint = tk.Frame(sf, bg=T["card"])
        hint.pack(fill="x", pady=(8, 4))
        tk.Label(hint,
                 text=("Thresholds, presets and alert channels "
                       "are now configured in "
                       "“Measurement Parameters”."),
                 bg=T["card"], fg=T["sub"], font=FONT_XS,
                 wraplength=520, justify="left", anchor="w",
                 padx=10, pady=8).pack(fill="x")

        # Bottom
        divider(pop, "h").pack(fill="x", pady=(8, 0))
        bot = tk.Frame(pop, bg=T["panel"]); bot.pack(fill="x", padx=16, pady=10)
        mkbtn(bot, "Close", self._close, style="ghost", pady=8).pack(side="right", padx=(8, 0))
        if not dev.is_logging:
            mkbtn(bot, "Start Recording", self._action_new,
                  style="success", pady=8).pack(side="left")

    def _save_settings(self):
        s = self.app.settings
        for key, var in self._alert_vars.items():
            try: s[key] = var.get()
            except Exception: pass
        # SMART-WAKE: persist wizard checkbox + alerts/day to global settings.
        try:
            s["email_alerts_enabled"] = bool(self._email_var.get())
        except Exception: pass
        try:
            apd = float(self._alerts_per_day_var.get())
            if apd < 0: apd = 0.0
            s["alerts_per_day"] = apd
        except Exception: pass
        iv_val = next((v for l, v in INTERVAL_OPTIONS if l == self._iv_var.get()), 10)
        s.setdefault("device_intervals", {})[self.mac] = iv_val
        # SMART-WAKE: persist battery config + autonomy estimate using the
        # smart-wake model so the indicator on the card matches what the
        # wizard showed.
        try:
            s["battery_enabled"]      = bool(self._bat_enabled_var.get())
            s["battery_capacity_mah"] = int(self._bat_cap_var.get())
            s["battery_type"]         = self._bat_type_var.get()
            if s["battery_enabled"]:
                _em_on = bool(s.get("email_alerts_enabled", False))
                _apd   = float(s.get("alerts_per_day", 0.0))
                if _apd < 0: _apd = 0.0
                s["battery_runtime_h"] = estimate_runtime_h(
                    float(self._bat_cap_var.get()),
                    self._bat_type_var.get(),
                    self._psave_code(),
                    iv_val,
                    email_awake=_em_on,
                    alerts_per_day=_apd)
            else:
                s["battery_runtime_h"] = 0.0
        except Exception:
            pass
        save_settings(s)
        return iv_val

    def _psave_code(self):
        # v3.15.0: 0 = Normal, 1 = Light Sleep, 2 = Deep Sleep.
        ps = self._psave_var.get()
        if ps.startswith("Deep Sleep"):
            return 2
        if ps.startswith("Light Sleep"):
            return 1
        return 0

    def _send_setup_sequence(self, iv_val, custom_fname):
        """Sends LOG:START, INTERVAL, then START_DS_COUNTDOWN if DS selected.
        The plate (firmware v22+) drives the 10-sec countdown itself and
        emits DS_COUNTDOWN:N notifies every second, then sleeps autonomously."""
        dev = self.dev
        psave_code = self._psave_code()
        if not (dev and dev.client and dev.connected):
            return

        # Build the filename Python will use locally and pass to the plate.
        ts = datetime.now().strftime("%Y%m%d_%H%M%S")
        fname = f"{dev.label}_{ts}.csv"
        if custom_fname:
            safe = "".join(c for c in custom_fname if c.isalnum() or c in "_-. ")
            safe = safe.strip().replace(" ", "_")
            if safe:
                if not safe.lower().endswith(".csv"): safe += ".csv"
                fname = safe

        async def _seq():
            try:
                # 1. TIME (so plate's RTC matches host).
                utc_off = int(datetime.now(timezone.utc).astimezone().utcoffset().total_seconds())
                local_epoch = int(time.time()) + utc_off
                await self.app._enqueue_ble(dev, f"TIME:{local_epoch}".encode())
                # Wait for time-synced status.
                synced = False
                for _ in range(10):
                    await asyncio.sleep(1.0)
                    await self.app._enqueue_ble(dev, b"GET_STATUS")
                    await asyncio.sleep(0.4)
                    if dev.time_synced:
                        synced = True; break
                if not synced:
                    self.app.root.after(0, lambda: self.app.log(
                        f"[{dev.label}] Time sync timeout - aborting", "warn"))
                    return
                # 2. INTERVAL
                await self.app._enqueue_ble(dev, f"INTERVAL:{iv_val}".encode())
                dev.remote_interval = iv_val
                # 2b. v3.15.0: explicit persistent opMode for firmware v3.3.0+.
                # 0 = Normal, 1 = Light Sleep, 2 = Deep Sleep.
                if psave_code == 2:
                    await self.app._enqueue_ble(dev, b"MODE:DS")
                elif psave_code == 1:
                    await self.app._enqueue_ble(dev, b"MODE:LIGHT_SLEEP")
                else:
                    await self.app._enqueue_ble(dev, b"MODE:NORMAL")
                await asyncio.sleep(0.2)
                # EMAIL_AWAKE: ALWAYS push EMAIL_EN:0|1 so the firmware-side
                # flag is synced to the wizard checkbox.  Firmware uses it
                # only to route DS-wake (full 30 s Normal window when ON,
                # silent runDsWakePath when OFF).  No effect in Normal mode.
                try:
                    ea_now = bool(self.app.settings.get(
                        "email_alerts_enabled", False))
                    await self.app._enqueue_ble(dev,
                        (b"EMAIL_EN:1" if ea_now else b"EMAIL_EN:0"))
                    if ea_now:
                        try:
                            await self.app._push_email_config_to_dev(dev)
                        except Exception: pass
                except Exception: pass
                # 3. LOG:START or LOG:APPEND (v3.10.1: continue mode)
                is_continue = getattr(dev, "_continue_mode", False)
                log_cmd = "LOG:APPEND" if is_continue else "LOG:START"
                await self.app._enqueue_ble(dev, f"{log_cmd}:{fname}".encode())
                self.app.root.after(0, lambda c=log_cmd, fn=fname, lbl=dev.label:
                    self.app.log(f"[{lbl}] {c}:{fn} sent", "ok"))
                # 4. If DS selected, ask plate to begin its 10-sec countdown.
                if psave_code == 2:
                    # Save assignment up-front so a crash is recoverable.
                    ds = self.app.settings.get("deep_sleep_assignments", {})
                    ds[dev.address] = {
                        "started_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                        "interval": iv_val,
                        "filename": fname,
                        "label": dev.label,
                        "short_addr": dev.short_addr,
                    }
                    self.app.settings["deep_sleep_assignments"] = ds
                    save_settings(self.app.settings)
                    dev._intentional_disconnect = True
                    dev.status_badge = "ds_countdown"
                    dev._ds_countdown = 10
                    self.app.root.after(0, lambda: self.app._refresh_board_card(dev.address))
                    await asyncio.sleep(0.4)
                    await self.app._enqueue_ble(dev, b"START_DS_COUNTDOWN:10")
                    self.app.root.after(0, lambda: self.app.log(
                        f"[{dev.label}] START_DS_COUNTDOWN:10 sent - plate is counting down",
                        "warn"))
                    # v3.16.3: KEEP_PB_ALIVE follow-up removed (powerbank
                    # keep-alive feature removed in firmware v3.3.5).
                # 5. Final STATUS poll.
                await asyncio.sleep(0.3)
                await self.app._enqueue_ble(dev, b"GET_STATUS")
            except Exception as e:
                self.app.root.after(0, lambda er=e: self.app.log(
                    f"[{dev.label}] Setup error: {er}", "err"))

        asyncio.run_coroutine_threadsafe(_seq(), self.app.loop)

    def _action_apply_live(self):
        """Live update INTERVAL / PSAVE / ALERTS without stopping the file."""
        iv_val = self._save_settings()
        psave_code = self._psave_code()
        dev = self.dev
        if not (dev and dev.client and dev.connected):
            self.app.toast.show("Device not connected", "err"); return

        async def _apply():
            try:
                changed = []
                if dev.remote_interval != iv_val:
                    await self.app._enqueue_ble(dev, f"INTERVAL:{iv_val}".encode())
                    dev.remote_interval = iv_val
                    iv_label = next((l for l, v in INTERVAL_OPTIONS if v == iv_val),
                                    f"{iv_val}s")
                    changed.append(f"interval={iv_label}")
                # If the user just switched into Deep Sleep mode, ask plate to
                # start its countdown.  This piggybacks on START_DS_COUNTDOWN.
                if psave_code == 2 and (dev.remote_psave or 0) != 2:
                    # Persist DS assignment first.
                    ds = self.app.settings.get("deep_sleep_assignments", {})
                    ds[dev.address] = {
                        "started_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                        "interval": iv_val,
                        "filename": (os.path.basename(dev.current_log_path)
                                     if dev.current_log_path else ""),
                        "label": dev.label,
                        "short_addr": dev.short_addr,
                    }
                    self.app.settings["deep_sleep_assignments"] = ds
                    save_settings(self.app.settings)
                    dev._intentional_disconnect = True
                    dev.status_badge = "ds_countdown"
                    dev._ds_countdown = 10
                    self.app.root.after(0, lambda: self.app._refresh_board_card(dev.address))
                    await asyncio.sleep(0.3)
                    await self.app._enqueue_ble(dev, b"START_DS_COUNTDOWN:10")
                    changed.append("power=Deep Sleep")
                # If user switched back to Normal, send PSAVE:OFF.
                if psave_code == 0 and (dev.remote_psave or 0) != 0:
                    await self.app._enqueue_ble(dev, b"PSAVE:OFF")
                    dev.remote_psave = 0
                    changed.append("power=Normal")
                # Final STATUS.
                await asyncio.sleep(0.3)
                await self.app._enqueue_ble(dev, b"GET_STATUS")
                if changed:
                    msg = "Updated: " + ", ".join(changed)
                    self.app.root.after(0, lambda m=msg: self.app.log(
                        f"[{dev.label}] {m}", "ok"))
                else:
                    self.app.root.after(0, lambda: self.app.toast.show(
                        "No changes detected", "warn"))
            except Exception as e:
                self.app.root.after(0, lambda er=e: self.app.log(
                    f"[{dev.label}] Live-update failed: {er}", "err"))

        asyncio.run_coroutine_threadsafe(_apply(), self.app.loop)
        self.pop.destroy()

    def _action_stop(self):
        """Spec point 11: send LOG:STOP, wait for LOG_STOPPED, auto-download
        log file, trigger OneDrive sync, update graph."""
        self._save_settings()
        self.app.settings.setdefault("auto_record_macs", {})[self.mac] = False
        self.app.settings.setdefault("pending_custom_names", {}).pop(self.mac, None)
        save_settings(self.app.settings)
        dev = self.dev
        if dev and dev.client and dev.connected:
            asyncio.run_coroutine_threadsafe(
                self.app._enqueue_ble(dev, b"LOG:STOP"), self.app.loop)
            # When LOG_STOPPED notify arrives, _on_data triggers
            # request_esp_log() automatically; that handles points 11/12.
        if dev and dev.is_logging:
            self.app.stop_csv(self.mac)
        self.app.toast.show(f"{dev.label}: stop requested", "warn")
        self.pop.destroy()

    def _action_new(self):
        dev = self.dev
        if dev and dev.is_logging:
            return  # already recording, _build hides Start button
        iv_val = self._save_settings()
        self.app.settings.setdefault("auto_record_macs", {})[self.mac] = True
        custom = self._fname_var.get().strip()
        self.app.settings.setdefault("pending_custom_names", {})[self.mac] = custom
        # v3.16.3: pb_alive_macs persistence removed (feature removed).
        save_settings(self.app.settings)
        self._send_setup_sequence(iv_val, custom_fname=custom)
        self.app.start_csv(self.mac, custom_name=custom)
        try: self.app._open_wizards.pop(self.mac, None)
        except Exception: pass
        self.pop.destroy()

    def _close(self):
        try: self.app._open_wizards.pop(self.mac, None)
        except Exception: pass
        self._save_settings()
        self.pop.destroy()


# ---------------------------------------------------------------
#  CONNECT-ACTION POPUP (spec point 10)
# ---------------------------------------------------------------
class ConnectActionPopup:
    """Click on a connected card -> popup.
       If recording: [Stop] [Edit] [Disconnect]
       If not recording: [Start Recording] [ESP32 Data] [Disconnect]
    """
    def __init__(self, app, mac):
        self.app, self.mac = app, mac
        self.dev = app.devices.get(mac)
        if not self.dev: return
        if not hasattr(app, "_open_popups"): app._open_popups = {}
        # v3.10.5: if a popup OR the Wizard is already open for this board — don't spawn another
        existing = app._open_popups.get(mac)
        if existing is not None:
            try:
                if existing.pop.winfo_exists():
                    existing.pop.lift(); existing.pop.focus_force()
                    return
            except Exception: pass
        wiz = getattr(app, "_open_wizards", {}).get(mac)
        if wiz is not None:
            try:
                if wiz.pop.winfo_exists():
                    wiz.pop.lift(); wiz.pop.focus_force()
                    return
            except Exception: pass
        app._open_popups[mac] = self
        self._build()

    def _build(self):
        dev = self.dev
        pop = tk.Toplevel(self.app.root)
        self.pop = pop
        pop.title(dev.display_label)
        pop.configure(bg=T["bg"])
        pop.resizable(False, False)
        center_popup(pop, 540, 440, self.app.root)
        pop.protocol("WM_DELETE_WINDOW", self._on_close)

        tk.Frame(pop, bg=dev.color, height=4).pack(fill="x")
        hdr = tk.Frame(pop, bg=T["panel"]); hdr.pack(fill="x")
        info_col = tk.Frame(hdr, bg=T["panel"])
        info_col.pack(side="left", padx=16, pady=12)
        tk.Label(info_col, text=dev.display_label, bg=T["panel"], fg=T["text"],
                 font=(FONT_FAMILY, 15, "bold")).pack(anchor="w")
        tk.Label(info_col, text=f"ESP32  -  {dev.address}",
                 bg=T["panel"], fg=T["sub"], font=FONT_XS).pack(anchor="w")

        self._status_frame = tk.Frame(pop, bg=T["bg"])
        self._status_frame.pack(fill="x", padx=16, pady=(8, 0))

        provider = self.app.settings.get("cloud_provider", "OneDrive")
        info_f = tk.Frame(pop, bg=T["card"]); info_f.pack(fill="x", padx=16, pady=(6, 0))
        self._info_lbl = tk.Label(info_f,
                 text=f"Last download: {time_ago(self.app.get_last_dl_time(self.mac))}   "
                      f"Sync({provider}): {time_ago(self.app._last_sync_time)}",
                 bg=T["card"], fg=T["sub"], font=FONT_XS,
                 pady=6, padx=12, anchor="w")
        self._info_lbl.pack(fill="x")

        divider(pop, "h", T["border"]).pack(fill="x", padx=16, pady=10)
        self._btn_frame = tk.Frame(pop, bg=T["bg"])
        self._btn_frame.pack(fill="x", padx=24)

        self.refresh_status()

    def refresh_status(self):
        try:
            if not self.pop.winfo_exists(): return
        except Exception:
            return
        dev = self.dev
        for w in self._status_frame.winfo_children(): w.destroy()
        if dev.is_logging:
            iv_label = next((l for l, v in INTERVAL_OPTIONS if v == dev.remote_interval),
                            f"{dev.remote_interval}s" if dev.remote_interval else "")
            fname = os.path.basename(dev.current_log_path) if dev.current_log_path else "recording..."
            tk.Label(self._status_frame, text="RECORDING",
                     bg=T["accentd"], fg=T["accent"],
                     font=(FONT_FAMILY, 12, "bold"),
                     pady=6, padx=12, anchor="w").pack(fill="x")
            tk.Label(self._status_frame, text=f"    {fname}",
                     bg=T["accentd"], fg=T["accent"],
                     font=FONT_MONO, padx=12, anchor="w").pack(fill="x")
            if iv_label:
                tk.Label(self._status_frame,
                         text=f"    every {iv_label}",
                         bg=T["accentd"], fg=T["accent"],
                         font=FONT_XS, padx=12, anchor="w").pack(fill="x", pady=(0, 6))
        else:
            tk.Label(self._status_frame, text="Not recording",
                     bg=T["card"], fg=T["sub"],
                     font=(FONT_FAMILY, 11), pady=8, padx=12, anchor="w").pack(fill="x")

        for w in self._btn_frame.winfo_children(): w.destroy()
        # v3.16.2: normal-height buttons that auto-stretch to parent's
        # full width via the Configure-event hook in RoundButton.
        if dev.is_logging:
            mkbtn(self._btn_frame, "Stop",
                  self._do_stop, style="danger",
                  pady=BTN_PADY + 2).pack(fill="x", pady=(0, 6))
            mkbtn(self._btn_frame, "Edit",
                  self._do_edit, style="primary",
                  pady=BTN_PADY + 2).pack(fill="x", pady=(0, 6))
            # v3.16.3: keep ESP32 Data accessible during recording too,
            # so user can monitor flash storage usage in real time.
            mkbtn(self._btn_frame, "ESP32 Data",
                  self._do_files, style="blue",
                  pady=BTN_PADY + 2).pack(fill="x", pady=(0, 6))
        else:
            mkbtn(self._btn_frame, "Start Recording",
                  self._do_start, style="success",
                  pady=BTN_PADY + 2).pack(fill="x", pady=(0, 6))
            # v3.16.18: edit thresholds/presets/alerts without starting
            # a recording.  Settings are saved straight to app.settings
            # and gauges refresh immediately.  Amber/yellow style so
            # the user can tell at-a-glance this is "configuration" and
            # NOT a recording action.
            mkbtn(self._btn_frame, "Measurement Parameters",
                  self._do_params, style="amber",
                  pady=BTN_PADY + 2).pack(fill="x", pady=(0, 6))
            mkbtn(self._btn_frame, "ESP32 Data",
                  self._do_files, style="blue",
                  pady=BTN_PADY + 2).pack(fill="x", pady=(0, 6))
        # v3.16.31: in Individual Wi-Fi mode, expose a per-device
        # Email/Wi-Fi configuration button so user can set unique
        # network + SMTP credentials for each board.
        try:
            if self.app.settings.get("wifi_mode", "unified") == "individual":
                mkbtn(self._btn_frame, "Email & Wi-Fi",
                      self._do_per_device_email, style="amber",
                      pady=BTN_PADY + 2).pack(fill="x", pady=(0, 6))
        except Exception: pass
        mkbtn(self._btn_frame, "Disconnect",
              self._do_disconnect, style="ghost",
              pady=BTN_PADY).pack(fill="x", pady=(0, 6))

    def _do_per_device_email(self):
        """v3.16.31: open per-device Wi-Fi/SMTP configuration dialog."""
        try:
            DevicePopup_open_email_dialog(self.app, self.dev, self.pop)
        except Exception as e:
            try: self.app.log(f"[EMAIL/INDIV] open error: {e}", "err")
            except Exception: pass

    def _do_stop(self):
        # LOG:STOP -> LOG_STOPPED -> auto-download -> sync (in _on_data).
        self.pop.destroy()
        dev = self.dev
        if dev and dev.client and dev.connected:
            asyncio.run_coroutine_threadsafe(
                self.app._enqueue_ble(dev, b"LOG:STOP"), self.app.loop)
        if dev and dev.is_logging:
            self.app.stop_csv(self.mac)

    def _do_edit(self):
        self.pop.destroy()
        RecordingWizard(self.app, self.mac)

    def _do_start(self):
        self.pop.destroy()
        RecordingWizard(self.app, self.mac)

    def _do_params(self):
        # v3.16.18: open the standalone Measurement Parameters dialog
        # — pure threshold/preset editor, no recording side-effects.
        self.pop.destroy()
        MeasurementParametersDialog(self.app)

    def _do_files(self):
        self.pop.destroy()
        DeviceFileManager(self.app, self.mac)

    def _do_disconnect(self):
        # Spec point 10: Disconnect button - only disconnect BLE,
        # no LOG:STOP, plate continues recording.
        self._on_close()
        self.app.disconnect_device(self.mac)

    def _on_close(self):
        if hasattr(self.app, "_open_popups"):
            self.app._open_popups.pop(self.mac, None)
        try: self.pop.destroy()
        except Exception: pass


# ---------------------------------------------------------------
#  MEASUREMENT PARAMETERS DIALOG (v3.16.18)
# ---------------------------------------------------------------
# Standalone dialog for editing the *observation* parameters — substrate
# preset + 6 thresholds (T/H/S low+high) + alert channels (email / sound /
# toast).  Independent from the Recording wizard: pressing "Save" only
# persists the values to app.settings, it does NOT touch recording state.
# Used by ZoneGauges, on-screen ⚠ flags and the alert pipeline.
class MeasurementParametersDialog:
    """Click "Measurement Parameters" → tune thresholds without recording."""

    # v3.16.22: three independent preset categories.  Each preset
    # touches only its own pair of thresholds (low, high) so the user
    # can mix-and-match — e.g. Winter temperature + Tropical humidity
    # + Sand soil.

    # v3.16.23: preset labels in plain English with the actual range
    # in parentheses — no botanical jargon, no Slovak-specific words.
    # Order is low-to-high so the dropdown reads as a scale.

    # SOIL MOISTURE — substrate moisture levels.
    SOIL_PRESETS = {
        "— Custom —":                  (None, None),
        "Very dry / Sand (10-50 %)":  (10.0, 50.0),
        "Dry (25-65 %)":              (25.0, 65.0),
        "Normal soil (35-75 %)":      (35.0, 75.0),
        "Moist (50-85 %)":            (50.0, 85.0),
        "Saturated (75-100 %)":       (75.0, 100.0),
    }

    # TEMPERATURE — by season / typical environment.
    TEMP_PRESETS = {
        "— Custom —":                (None, None),
        "Winter / Cold (0-15 °C)":  (0.0,  15.0),
        "Spring / Cool (10-22 °C)": (10.0, 22.0),
        "Room / Mild (18-26 °C)":   (18.0, 26.0),
        "Summer / Warm (20-30 °C)": (20.0, 30.0),
        "Tropical / Hot (25-35 °C)":(25.0, 35.0),
    }

    # AIR HUMIDITY — common descriptors with the range visible.
    HUM_PRESETS = {
        "— Custom —":          (None, None),
        "Very dry (15-35 %)":  (15.0, 35.0),
        "Dry (30-50 %)":       (30.0, 50.0),
        "Normal (40-60 %)":    (40.0, 60.0),
        "Humid (55-75 %)":     (55.0, 75.0),
        "Very humid (70-90 %)":(70.0, 90.0),
    }

    THRESHOLD_FIELDS = [
        # (enable-key, value-key, label, min, max, unit)
        ("alert_temp_low_enabled",  "alert_temp_low",  "Temp low below",   -20.0, 50.0, "°C"),
        ("alert_temp_high_enabled", "alert_temp_high", "Temp high above",  -20.0, 80.0, "°C"),
        ("alert_hum_low_enabled",   "alert_hum_low",   "Humidity low",       0.0, 100.0, "%"),
        ("alert_hum_high_enabled",  "alert_hum_high",  "Humidity high",      0.0, 100.0, "%"),
        ("alert_soil_low_enabled",  "alert_soil_low",  "Soil low",           0.0, 100.0, "%"),
        ("alert_soil_high_enabled", "alert_soil_high", "Soil high",          0.0, 100.0, "%"),
    ]

    def __init__(self, app):
        self.app = app
        self._vars = {}
        self._build()

    def _build(self):
        pop = tk.Toplevel(self.app.root)
        self.pop = pop
        pop.title("Measurement Parameters")
        pop.configure(bg=T["bg"])
        # v3.16.30: resizable + bigger default so the Save/Cancel row at
        # the bottom is always visible (was getting cut off on Windows
        # where font metrics push content past the 620-px default).
        pop.resizable(True, True)
        center_popup(pop, 620, 760, self.app.root)
        pop.minsize(560, 520)

        # Header strip in accent colour.
        tk.Frame(pop, bg=T["accent"], height=4).pack(fill="x")
        hdr = tk.Frame(pop, bg=T["panel"]); hdr.pack(fill="x")
        tk.Label(hdr, text="Measurement Parameters",
                 bg=T["panel"], fg=T["text"],
                 font=(FONT_FAMILY, 14, "bold")
                 ).pack(side="left", padx=16, pady=12)
        tk.Label(hdr,
                 text="Tune thresholds + alerts. Save = persist only "
                      "(does NOT start recording).",
                 bg=T["panel"], fg=T["sub"],
                 font=FONT_XS, wraplength=460, justify="left"
                 ).pack(side="left", padx=(0, 12))

        # v3.16.30: Bottom button row is packed FIRST with side="bottom"
        # so it claims a fixed strip at the bottom of the window BEFORE
        # the body's fill="both" / expand=True consumes all space.  This
        # guarantees the Save/Cancel buttons stay visible regardless of
        # window height or content overflow on any platform.
        bot = tk.Frame(pop, bg=T["panel"])
        bot.pack(side="bottom", fill="x", padx=16, pady=10)
        mkbtn(bot, "Cancel", self._close, style="ghost", pady=8
              ).pack(side="right", padx=(8, 0))
        mkbtn(bot, "Save", self._save, style="success", pady=8
              ).pack(side="right")
        tk.Frame(pop, bg=T["border"], height=1
                 ).pack(side="bottom", fill="x")

        body = tk.Frame(pop, bg=T["bg"])
        body.pack(fill="both", expand=True, padx=16, pady=12)

        s = self.app.settings

        # ----- Three independent preset dropdowns -----
        # Each one only touches its own (low, high) pair so the user
        # can combine them freely (e.g. Winter temp + Tropical humidity).
        self._preset_vars = {}

        def _make_preset_row(title, key_prefix, presets, lo_key, hi_key,
                             saved_key):
            tk.Label(body, text=title,
                     bg=T["bg"], fg=T["accent"],
                     font=(FONT_FAMILY, 8, "bold")
                     ).pack(anchor="w", pady=(0, 4))
            row = tk.Frame(body, bg=T["bg"]); row.pack(fill="x", pady=(0, 8))
            var = tk.StringVar(value=s.get(saved_key, "— Custom —"))
            self._preset_vars[saved_key] = var
            cb = ttk.Combobox(row, textvariable=var,
                              values=list(presets.keys()),
                              state="readonly", width=34, font=FONT_SM)
            cb.pack(side="left")
            def _apply(*_):
                p = presets.get(var.get())
                if p is None or p[0] is None: return
                lo, hi = p
                if lo_key in self._vars:
                    try: self._vars[lo_key].set(lo)
                    except Exception: pass
                if hi_key in self._vars:
                    try: self._vars[hi_key].set(hi)
                    except Exception: pass
            cb.bind("<<ComboboxSelected>>", _apply)

        _make_preset_row("SOIL MOISTURE PRESET (Substrate)",
                         "soil", self.SOIL_PRESETS,
                         "alert_soil_low", "alert_soil_high",
                         "soil_preset")
        _make_preset_row("TEMPERATURE PRESET (Season)",
                         "temp", self.TEMP_PRESETS,
                         "alert_temp_low", "alert_temp_high",
                         "temp_preset")
        _make_preset_row("AIR HUMIDITY PRESET (Plant type)",
                         "hum",  self.HUM_PRESETS,
                         "alert_hum_low", "alert_hum_high",
                         "hum_preset")

        # ----- Thresholds grid -----
        tk.Label(body, text="THRESHOLDS",
                 bg=T["bg"], fg=T["accent"],
                 font=(FONT_FAMILY, 8, "bold")
                 ).pack(anchor="w", pady=(2, 4))
        grid = tk.Frame(body, bg=T["bg"]); grid.pack(fill="x", pady=(0, 12))
        grid.columnconfigure(0, weight=1); grid.columnconfigure(1, weight=1)

        for idx, (ke, kv, label, vmin, vmax, unit) in enumerate(self.THRESHOLD_FIELDS):
            r, c = idx // 2, idx % 2
            cell = tk.Frame(grid, bg=T["card"])
            cell.grid(row=r, column=c, padx=(0, 6) if c == 0 else 0,
                      pady=3, sticky="ew")
            top = tk.Frame(cell, bg=T["card"]); top.pack(fill="x", padx=8, pady=(5, 1))
            ev = tk.BooleanVar(value=bool(s.get(ke, True)))
            tk.Checkbutton(top, variable=ev, bg=T["card"],
                           selectcolor=T["accentd"], activebackground=T["card"],
                           text=label, fg=T["sub2"], font=FONT_XS,
                           anchor="w", cursor="hand2"
                           ).pack(side="left")
            self._vars[ke] = ev
            br = tk.Frame(cell, bg=T["card"]); br.pack(fill="x", padx=8, pady=(0, 6))
            vv = tk.DoubleVar(value=float(s.get(kv, vmin)))
            sp = tk.Spinbox(br, from_=vmin, to=vmax, increment=0.5, width=7,
                            textvariable=vv, font=FONT_SM,
                            bg=T["card2"], fg=T["text"],
                            buttonbackground=T["border"], relief="flat",
                            highlightthickness=1,
                            highlightbackground=T["border"], bd=0)
            sp.pack(side="left")
            tk.Label(br, text=unit, bg=T["card"], fg=T["sub"],
                     font=FONT_XS).pack(side="left", padx=4)
            self._vars[kv] = vv

        # ----- Alert channels -----
        tk.Label(body, text="ALERT CHANNELS",
                 bg=T["bg"], fg=T["accent"],
                 font=(FONT_FAMILY, 8, "bold")
                 ).pack(anchor="w", pady=(4, 4))
        ch = tk.Frame(body, bg=T["bg"]); ch.pack(fill="x")
        # Email alerts
        # EMAIL_AWAKE: the e-mail-alerts checkbox lives in the Recording
        # Wizard now (it has the interval/power context to enforce the
        # DS ≥ 5 min rule and show the EMAIL_AWAKE battery-drain warning).

        # In-app toast
        ts = tk.BooleanVar(value=bool(s.get("toast_alerts_enabled", True)))
        self._vars["toast_alerts_enabled"] = ts
        tk.Checkbutton(ch, variable=ts, bg=T["bg"],
                       selectcolor=T["accentd"], activebackground=T["bg"],
                       text="In-app toast on threshold breach",
                       fg=T["text"], font=FONT_SM,
                       anchor="w", cursor="hand2"
                       ).pack(anchor="w", pady=(6, 0))

        # Sound
        sn = tk.BooleanVar(value=bool(s.get("alert_sound_enabled", True)))
        self._vars["alert_sound_enabled"] = sn
        tk.Checkbutton(ch, variable=sn, bg=T["bg"],
                       selectcolor=T["accentd"], activebackground=T["bg"],
                       text="System sound on threshold breach",
                       fg=T["text"], font=FONT_SM,
                       anchor="w", cursor="hand2"
                       ).pack(anchor="w", pady=(6, 0))

        # v3.16.30: button row already packed at top of _build with
        # side="bottom" so it's always visible.  No more buttons here.

    def _save(self):
        s = self.app.settings
        # Persist all vars by their key.
        for key, var in self._vars.items():
            try:
                s[key] = var.get()
            except Exception:
                pass
        # v3.16.22: three preset selections (soil / temp / hum).
        for saved_key, var in self._preset_vars.items():
            try:
                s[saved_key] = var.get()
            except Exception:
                pass
        save_settings(s)
        try: self.app.log("[MEAS] Measurement Parameters saved", "ok")
        except Exception: pass
        try: self.app.toast.show("Measurement Parameters saved", "ok")
        except Exception: pass
        # Refresh gauge thresholds for already-built device tabs so the
        # change is visible immediately without waiting for next reading.
        try:
            for dev in self.app.devices.values():
                for bar_attr, lo_key, hi_key in (
                    ("_temp_bar", "alert_temp_low",  "alert_temp_high"),
                    ("_hum_bar",  "alert_hum_low",   "alert_hum_high"),
                    ("_soil_bar", "alert_soil_low",  "alert_soil_high"),
                ):
                    bar = getattr(dev, bar_attr, None)
                    if bar is None: continue
                    bar.set_thresholds(s.get(lo_key), s.get(hi_key))
        except Exception: pass
        self._close()

    def _close(self):
        try: self.pop.destroy()
        except Exception: pass


# ---------------------------------------------------------------
#  DEVICE FILE MANAGER (spec point 10: ESP32 Data button)
# ---------------------------------------------------------------
class DeviceFileManager:
    def __init__(self, app, mac):
        self.app, self.mac = app, mac
        self.dev = app.devices.get(mac)
        if not self.dev: return
        self._files = []
        self._selected = set()
        # v3.16.28: register so the app can push back the ESP32
        # file-list once LIST_END arrives.
        if not hasattr(app, "_open_file_managers"):
            app._open_file_managers = {}
        app._open_file_managers[mac] = self
        self._esp_files = []          # list of (fname, size) on ESP32
        self._build()

    def _build(self):
        dev = self.dev
        pop = tk.Toplevel(self.app.root); self.pop = pop
        pop.title(f"{dev.display_label} - ESP32 Data")
        pop.configure(bg=T["bg"])
        pop.grab_set()
        pop.resizable(True, True)
        center_popup(pop, 900, 600, self.app.root)

        hdr = tk.Frame(pop, bg=T["panel"]); hdr.pack(fill="x")
        tk.Frame(hdr, bg=dev.color, width=5).pack(side="left", fill="y")
        tk.Label(hdr, text=f"  {dev.display_label}",
                 bg=T["panel"], fg=T["text"],
                 font=(FONT_FAMILY, 13, "bold"), pady=10).pack(side="left")

        # v3.16.3: ESP32 STORAGE indicator (capacity bar + records-left estimate).
        # Shows how much of LittleFS flash is used and how many records / how
        # many days of recording fit at the current INTERVAL.
        mem_outer = tk.Frame(pop, bg=T["panel"])
        mem_outer.pack(fill="x", padx=12, pady=(8, 0))
        mem_top = tk.Frame(mem_outer, bg=T["panel"])
        mem_top.pack(fill="x", pady=(0, 4))
        tk.Label(mem_top, text="ESP32 STORAGE",
                 bg=T["panel"], fg=T["sub"],
                 font=(FONT_FAMILY, 8, "bold")).pack(side="left")
        self._mem_detail = tk.Label(mem_top, text="",
                                    bg=T["panel"], fg=T["sub2"], font=FONT_XS)
        self._mem_detail.pack(side="right")
        bar_outer = tk.Frame(mem_outer, bg=T["border"], height=14)
        bar_outer.pack(fill="x"); bar_outer.pack_propagate(False)
        self._mem_bar_canvas = tk.Canvas(bar_outer, height=14,
                                         bg=T["card2"], highlightthickness=0)
        self._mem_bar_canvas.pack(fill="both", expand=True)
        self._mem_bar_canvas.bind("<Configure>", lambda e: self._draw_mem_bar())
        self._mem_hint_lbl = tk.Label(mem_outer, text="",
                                      bg=T["panel"], fg=T["sub"], font=FONT_XS)
        self._mem_hint_lbl.pack(anchor="w", pady=(4, 0))
        self._mem_bar_pct = 0.0
        self._mem_bar_color = T["accent"]
        self._refresh_mem_bar()

        # Periodic refresh — picks up new STATUS values (used/total update
        # on every STATUS notify from ESP32, ~10s) and re-applies the
        # disabled state of destructive buttons if recording state changed.
        def _tick_mem():
            try:
                if not self.pop.winfo_exists(): return
                self._refresh_mem_bar()
                self._update_dangerous_buttons()
                self.pop.after(2000, _tick_mem)
            except Exception: pass
        self.pop.after(2000, _tick_mem)

        body = tk.Frame(pop, bg=T["bg"]); body.pack(fill="both", expand=True, padx=10, pady=8)
        # Left: list
        left = tk.Frame(body, bg=T["panel"])
        left.pack(side="left", fill="both", expand=True, padx=(0, 6))

        # v3.16.28: tab-row at the top — switch between "files actually on
        # the ESP32 flash" (live LIST_FILES query over BLE) and "local CSV
        # files mirrored on disk".  Default = ESP32 Flash; the user can
        # always click "Local CSV" to see what's already downloaded.
        tab_row = tk.Frame(left, bg=T["panel"])
        tab_row.pack(fill="x", padx=10, pady=(8, 0))
        self._view_mode = "esp32"   # "esp32" or "local"
        self._tab_lbls = {}
        for key, txt in (("esp32", "Files on ESP32 flash"),
                         ("local", "Local CSV files")):
            b = tk.Label(tab_row, text=txt,
                         bg=T["accentd"] if key == "esp32" else T["card2"],
                         fg=T["accent"] if key == "esp32" else T["sub"],
                         font=(FONT_FAMILY, 9, "bold"),
                         padx=12, pady=6, cursor="hand2")
            b.pack(side="left", padx=(0, 4))
            b.bind("<Button-1>", lambda e, k=key: self._switch_view(k))
            self._tab_lbls[key] = b

        top_row = tk.Frame(left, bg=T["panel"]); top_row.pack(fill="x", padx=10, pady=(6, 4))
        # Title + action buttons rebuilt by _switch_view to match the mode.
        self._mode_title_lbl = tk.Label(top_row, text="", bg=T["panel"],
                                        fg=T["sub2"],
                                        font=(FONT_FAMILY, 9, "bold"))
        self._mode_title_lbl.pack(side="left")
        self._mode_action_frame = tk.Frame(top_row, bg=T["panel"])
        self._mode_action_frame.pack(side="right")

        list_outer = tk.Frame(left, bg=T["logbg"])
        list_outer.pack(fill="both", expand=True, padx=8, pady=(0, 4))
        list_canvas = tk.Canvas(list_outer, bg=T["logbg"], highlightthickness=0)
        list_sb = tk.Scrollbar(list_outer, orient="vertical", command=list_canvas.yview)
        list_canvas.configure(yscrollcommand=list_sb.set)
        list_sb.pack(side="right", fill="y")
        list_canvas.pack(side="left", fill="both", expand=True)
        self._list_inner = tk.Frame(list_canvas, bg=T["logbg"])
        self._list_win_id = list_canvas.create_window((0, 0),
                                                       window=self._list_inner, anchor="nw")
        self._list_inner.bind("<Configure>",
            lambda e: list_canvas.configure(scrollregion=list_canvas.bbox("all")))
        list_canvas.bind("<Configure>",
            lambda e: list_canvas.itemconfig(self._list_win_id, width=e.width))
        if IS_MAC:
            list_canvas.bind("<MouseWheel>",
                lambda e: list_canvas.yview_scroll(-1 if e.delta > 0 else 1, "units"))
        else:
            list_canvas.bind("<MouseWheel>",
                lambda e: list_canvas.yview_scroll(int(-1 * (e.delta / 120)), "units"))
        self._list_canvas = list_canvas
        self._check_vars = {}
        self._info_lbl = tk.Label(left, text="", bg=T["panel"],
                                  fg=T["sub"], font=FONT_XS)
        self._info_lbl.pack(anchor="w", padx=10, pady=(0, 4))

        # Right: actions
        right = tk.Frame(body, bg=T["panel"], width=260)
        right.pack(side="left", fill="y"); right.pack_propagate(False)
        tk.Label(right, text="ACTIONS", bg=T["panel"], fg=T["accent"],
                 font=(FONT_FAMILY, 9, "bold")).pack(anchor="w", padx=12, pady=(14, 4))
        self._sel_lbl = tk.Label(right, text="No files selected",
                                 bg=T["panel"], fg=T["sub"], font=FONT_XS)
        self._sel_lbl.pack(anchor="w", padx=12, pady=(2, 6))
        mkbtn(right, "Save Selected (ZIP)",
              self._zip_selected, style="ghost").pack(fill="x", padx=12, pady=2)
        # v3.16.3: keep refs to destructive buttons so we can gray them out
        # while recording is active.
        self._del_btn = mkbtn(right, "Delete Selected",
                              self._delete_selected, style="danger")
        self._del_btn.pack(fill="x", padx=12, pady=2)
        self._clear_btn = mkbtn(right, "Clear ESP32 Memory",
                                self._clear_esp_memory_safe, style="danger")
        self._clear_btn.pack(fill="x", padx=12, pady=(12, 2))
        self._update_dangerous_buttons()

        # ── Syslog ──────────────────────────────────────────────────────────
        tk.Frame(right, bg=T.get("sep", T["panel"]), height=1).pack(fill="x", padx=12, pady=(14, 6))
        tk.Label(right, text="FIRMWARE LOG", bg=T["panel"], fg=T["accent"],
                 font=(FONT_FAMILY, 9, "bold")).pack(anchor="w", padx=12, pady=(0, 4))
        mkbtn(right, "Download Syslog",
              self._download_syslog, style="blue").pack(fill="x", padx=12, pady=2)
        mkbtn(right, "Clear Syslog on ESP32",
              self._clear_syslog, style="danger").pack(fill="x", padx=12, pady=2)
        tk.Frame(right, bg=T["panel"]).pack(fill="y", expand=True)
        mkbtn(right, "Close", self._on_close_filemgr, style="ghost"
              ).pack(fill="x", padx=12, pady=12)

        # v3.16.28: start in the ESP32-flash view by default — that's
        # what the user really cares about when they open this window.
        self._switch_view("esp32")

    def _refresh_mem_bar(self):
        """v3.16.3: update ESP32 STORAGE indicator using latest STATUS values
        (dev.spiffs_used / dev.spiffs_total set by _on_data parser).
        Bytes-per-record (BPR) is approximated as 40 bytes for the standard
        CSV row 'DateTime;T;H;S;Device'."""
        dev = self.dev
        try:
            if not self.pop.winfo_exists(): return
        except Exception: return
        used, total = dev.spiffs_used, dev.spiffs_total
        if used is None or total is None or total == 0:
            try:
                self._mem_detail.configure(text="Waiting for ESP32 status…")
                self._mem_hint_lbl.configure(text="")
            except Exception: pass
            return
        free = max(0, total - used)
        pct  = min(1.0, used / total)
        c = T["accent"] if pct < 0.60 else (T["amber"] if pct < 0.85 else T["red"])
        self._mem_bar_pct = pct
        self._mem_bar_color = c
        try:
            self._mem_detail.configure(
                text=f"{used/1024:.0f} KB used  /  {total/1024:.0f} KB total  ({pct*100:.0f}%)",
                fg=c)
        except Exception: pass
        iv = dev.remote_interval or self.app.settings.get("record_interval", 10)
        # Format interval as human-readable label (e.g. "10 sec", "5 min", "1 hour").
        try:
            iv_label = next((l for l, v in INTERVAL_OPTIONS if v == iv), None)
        except Exception:
            iv_label = None
        if not iv_label:
            if   iv < 60:    iv_label = f"{int(iv)} sec"
            elif iv < 3600:  iv_label = f"{int(iv/60)} min"
            else:            iv_label = f"{iv/3600:.1f} h"
        BPR = 40   # ~ bytes per CSV row
        rows_left = free // BPR if BPR > 0 else 0
        sec = rows_left * iv
        if   sec < 3600:  ts = f"~{int(sec/60)} min"
        elif sec < 86400: ts = f"~{sec/3600:.1f} h"
        else:             ts = f"~{sec/86400:.1f} days"
        rec_state = "while recording" if dev.is_logging else "if recording"
        if free > BPR:
            hint = (f"Free: {free/1024:.0f} KB  ·  ~{int(rows_left):,} records  "
                    f"·  fills in {ts} {rec_state} every {iv_label}")
        else:
            hint = "Storage nearly full — download and clear ESP32 log"
        try:
            self._mem_hint_lbl.configure(
                text=hint,
                fg=T["red"] if pct >= 0.85 else T["sub"])
        except Exception: pass
        self._draw_mem_bar()

    def _draw_mem_bar(self):
        try:
            c = self._mem_bar_canvas
            if not self.pop.winfo_exists(): return
            pct = getattr(self, "_mem_bar_pct", 0.0)
            col = getattr(self, "_mem_bar_color", T["accent"])
            w = c.winfo_width(); h = c.winfo_height() or 14
            if w < 2: return
            c.delete("all")
            c.create_rectangle(0, 0, w, h, fill=T["card2"], outline="")
            fw = max(0, int(w * pct))
            if fw > 0: c.create_rectangle(0, 0, fw, h, fill=col, outline="")
            for m in (0.6, 0.85):
                x = int(w * m)
                c.create_line(x, 0, x, h, fill=T["border"], width=1)
        except Exception: pass

    def _get_files(self):
        files, seen = [], set()
        label = (self.dev.label or "").strip()
        prefix_lower = (label + "_").lower()
        # v3.16.27: scan ALSO the user-configured OneDrive / cloud
        # folder (and its LOG/ subfolder).  Previously only the default
        # log_dir was scanned, so files written directly to the cloud
        # mirror were invisible in this window.
        scan_dirs = [self.app.log_dir, self.app.separately_dir]
        try:
            od = (self.app.settings.get("onedrive_folder") or "").strip()
            if od and os.path.isdir(od):
                scan_dirs.append(od)
                od_log = os.path.join(od, "LOG")
                if os.path.isdir(od_log):
                    scan_dirs.append(od_log)
        except Exception:
            pass
        for d in scan_dirs:
            if not d or not os.path.isdir(d): continue
            try: entries = os.listdir(d)
            except Exception: continue
            for fname in entries:
                if not fname.lower().endswith(".csv"): continue
                fp = os.path.join(d, fname)
                if fp in seen: continue
                fname_lower = fname.lower()
                belongs = fname_lower.startswith(prefix_lower)
                if not belongs: continue
                seen.add(fp)
                try: mt = os.path.getmtime(fp); sz = os.path.getsize(fp)
                except Exception: mt = sz = 0
                files.append((fp, fname, mt, sz))
        files.sort(key=lambda x: x[2], reverse=True)
        return files

    # ── v3.16.28: ESP32 flash file browser ─────────────────────────
    def _switch_view(self, mode):
        """Switch between ESP32-flash and local-CSV views."""
        if mode not in ("esp32", "local"):
            return
        self._view_mode = mode
        # Re-style the tab labels.
        for k, lbl in self._tab_lbls.items():
            try:
                if k == mode:
                    lbl.configure(bg=T["accentd"], fg=T["accent"])
                else:
                    lbl.configure(bg=T["card2"], fg=T["sub"])
            except Exception: pass
        # Repaint the action-row area + the actual list.
        try:
            for w in self._mode_action_frame.winfo_children(): w.destroy()
        except Exception: pass
        if mode == "esp32":
            self._mode_title_lbl.configure(text="Files on ESP32 flash")
            mkbtn(self._mode_action_frame, "Refresh ESP32",
                  lambda: self.app.request_esp_file_list(self.mac),
                  style="blue", pady=5, padx=10).pack(side="right")
            self._refresh_esp_list_ui([])
            try: self.app.request_esp_file_list(self.mac)
            except Exception: pass
        else:
            self._mode_title_lbl.configure(text="Local CSV files")
            mkbtn(self._mode_action_frame, "Refresh",
                  self._refresh_file_list,
                  style="ghost", pady=5, padx=10).pack(side="right")
            self._refresh_file_list()

    def update_esp_file_list(self, files):
        """Called from app after LIST_END finishes.  `files` is a list of
        (fname, size_bytes) tuples."""
        self._esp_files = files or []
        if self._view_mode == "esp32":
            self._refresh_esp_list_ui(self._esp_files)

    def _refresh_esp_list_ui(self, files):
        try:
            for w in self._list_inner.winfo_children(): w.destroy()
        except Exception: return
        if not files:
            tk.Label(self._list_inner,
                     text=("Waiting for ESP32 to respond…\n"
                           "(if list stays empty, press \"Refresh ESP32\")"),
                     bg=T["logbg"], fg=T["sub"],
                     font=FONT_XS, justify="center", pady=20).pack(fill="x")
            self._info_lbl.configure(text="0 file(s) on ESP32")
            return
        cur_active = (self.dev.current_log_path
                      and os.path.basename(self.dev.current_log_path).lstrip("/"))
        for idx, (fname, size) in enumerate(files):
            is_cur = (cur_active and
                      fname.lstrip("/") == cur_active and
                      self.dev.is_logging)
            row_bg = T.get("redd", T["card"]) if is_cur else (
                T["card2"] if idx % 2 == 0 else T["card"])
            row = tk.Frame(self._list_inner, bg=row_bg)
            row.pack(fill="x", pady=1)
            # Status icon (recording = red dot, otherwise small bullet).
            tk.Label(row, text=("●" if is_cur else "·"),
                     bg=row_bg, fg=T["red"] if is_cur else T["sub"],
                     font=(FONT_FAMILY, 13 if is_cur else 11, "bold"),
                     padx=10).pack(side="left")
            tk.Label(row, text=fname,
                     bg=row_bg,
                     fg=T["red"] if is_cur else T["text"],
                     font=FONT_MONO, anchor="w"
                     ).pack(side="left", padx=4)
            if is_cur:
                tk.Label(row, text="RECORDING",
                         bg=row_bg, fg=T["red"],
                         font=(FONT_FAMILY, 8, "bold")).pack(side="left", padx=6)
            tk.Label(row, text=f"{size/1024:.1f} KB" if size else "-",
                     bg=row_bg, fg=T["sub"], font=FONT_XS).pack(side="right", padx=8)
            # Per-row action buttons.
            mkbtn(row, "Delete",
                  lambda f=fname: self._esp_delete_confirm(f),
                  style="danger", pady=2, padx=8,
                  width=8).pack(side="right", padx=4)
            mkbtn(row, "Download",
                  lambda f=fname: self.app.request_esp_file_download(self.mac, f),
                  style="blue", pady=2, padx=8,
                  width=10).pack(side="right", padx=2)
        self._info_lbl.configure(text=f"{len(files)} file(s) on ESP32")

    def _esp_delete_confirm(self, fname):
        if not messagebox.askyesno(
                "Delete from ESP32?",
                f"Permanently delete file from ESP32 flash?\n\n{fname}\n\n"
                f"This action cannot be undone."):
            return
        # Block deletion of the actively-recording file.
        cur = (self.dev.current_log_path
               and os.path.basename(self.dev.current_log_path).lstrip("/"))
        if cur and fname.lstrip("/") == cur and self.dev.is_logging:
            messagebox.showwarning(
                "Cannot delete",
                f"{fname} is currently being recorded to.\n"
                f"Stop recording first.")
            return
        self.app.request_esp_file_delete(self.mac, fname)

    # ── existing local-file list rendering ────────────────────────────

    def _refresh_file_list(self):
        for w in self._list_inner.winfo_children(): w.destroy()
        self._check_vars.clear()
        self._files = self._get_files()
        cur_path = self.dev.current_log_path
        # v3.16.3: track the locked (currently-recording) file for animation
        # and for safety filtering in delete / zip operations.
        self._locked_file = None
        self._rec_indicator_lbls = []
        is_logging = bool(self.dev.is_logging)
        for idx, (fp, fname, mt, sz) in enumerate(self._files):
            is_cur = (cur_path and
                      os.path.normpath(cur_path) == os.path.normpath(fp))
            is_locked = is_cur and is_logging
            if is_locked:
                # Soft red tint for the active recording row.
                row_bg = T.get("redd", T["card"])
            else:
                row_bg = T["card2"] if idx % 2 == 0 else T["card"]
            row = tk.Frame(self._list_inner, bg=row_bg,
                           cursor=("" if is_locked else "hand2"))
            row.pack(fill="x", pady=1)
            var = tk.BooleanVar(value=False)
            self._check_vars[fp] = var
            if is_locked:
                # Red blinking dot instead of checkbox; not selectable.
                cb_lbl = tk.Label(row, text="●",
                                  bg=row_bg, fg=T["red"],
                                  font=(FONT_FAMILY, 13, "bold"),
                                  padx=10)
                self._locked_file = fp
                self._rec_indicator_lbls.append(cb_lbl)
            else:
                cb_lbl = tk.Label(row, text="[ ]",
                                  bg=row_bg, fg=T["accent"],
                                  font=(FONT_FAMILY, 11), cursor="hand2",
                                  padx=10)
            cb_lbl.pack(side="left")
            mt_str = datetime.fromtimestamp(mt).strftime("%Y-%m-%d %H:%M") if mt else "?"
            sz_str = f"{sz/1024:.1f} KB" if sz else "-"
            name_text = fname
            name_color = (T["red"] if is_locked
                          else (T["accent"] if is_cur else T["text"]))
            tk.Label(row, text=name_text,
                     bg=row_bg, fg=name_color,
                     font=FONT_MONO, anchor="w").pack(side="left", padx=4)
            if is_locked:
                tk.Label(row, text="RECORDING",
                         bg=row_bg, fg=T["red"],
                         font=(FONT_FAMILY, 8, "bold")).pack(side="left", padx=6)
            tk.Label(row, text=mt_str, bg=row_bg, fg=T["sub"],
                     font=FONT_XS).pack(side="right", padx=4)
            tk.Label(row, text=sz_str, bg=row_bg, fg=T["sub"],
                     font=FONT_XS).pack(side="right", padx=8)
            if not is_locked:
                def _toggle(e, v=var, cl=cb_lbl, f=fp):
                    v.set(not v.get())
                    if v.get(): self._selected.add(f); cl.configure(text="[x]")
                    else:       self._selected.discard(f); cl.configure(text="[ ]")
                    self._update_sel_label()
                for w in (row, cb_lbl):
                    w.bind("<Button-1>", _toggle)
        self._info_lbl.configure(text=f"{len(self._files)} CSV file(s)")
        # Make sure the locked file is never accidentally in selection.
        if self._locked_file and self._locked_file in self._selected:
            self._selected.discard(self._locked_file)
            self._update_sel_label()
        # Start / restart blink animation for the recording-indicator dot.
        self._start_rec_blink()

    def _start_rec_blink(self):
        """v3.16.3: pulse the red ● dot next to the active recording file
        so the user has an unmistakable visual cue that file is locked."""
        if not getattr(self, "_rec_indicator_lbls", None): return
        if getattr(self, "_blink_running", False): return
        self._blink_running = True
        self._blink_state = True
        def _tick():
            try:
                if not self.pop.winfo_exists():
                    self._blink_running = False; return
            except Exception:
                self._blink_running = False; return
            if not self._rec_indicator_lbls:
                self._blink_running = False; return
            on_color  = T["red"]
            off_color = T.get("redd", T["card"])
            self._blink_state = not self._blink_state
            for lbl in list(self._rec_indicator_lbls):
                try: lbl.configure(fg=on_color if self._blink_state else off_color)
                except Exception: pass
            self.pop.after(550, _tick)
        self.pop.after(550, _tick)

    def _update_sel_label(self):
        n = len(self._selected)
        self._sel_lbl.configure(text=f"{n} file(s) selected" if n else "No files selected",
                                fg=T["accent"] if n else T["sub"])

    def _download_esp_log(self):
        self.app.request_esp_log(self.mac)
        self.pop.after(2000, self._refresh_file_list)

    def _download_syslog(self):
        self.app.request_syslog(self.mac)

    def _clear_syslog(self):
        if not messagebox.askyesno("Clear Syslog",
                "Delete firmware syslog on ESP32?\nCannot be undone."):
            return
        dev = self.app.devices.get(self.mac)
        if dev and dev.client and dev.connected:
            asyncio.run_coroutine_threadsafe(
                self.app._enqueue_ble(dev, b"CLEAR_SYSLOG"), self.app.loop)

    def _on_close_filemgr(self):
        """v3.16.28: cleanly remove this popup from the app's registry so
        a stray LIST_END after window-close doesn't crash."""
        try:
            if hasattr(self.app, "_open_file_managers"):
                self.app._open_file_managers.pop(self.mac, None)
        except Exception: pass
        try: self.pop.destroy()
        except Exception: pass

    def _zip_selected(self):
        # v3.16.3: defense-in-depth — also strip the locked file from the
        # selection in case it slipped through (e.g. selected before
        # recording started).
        locked = getattr(self, "_locked_file", None)
        if locked and locked in self._selected:
            self._selected.discard(locked)
        if not self._selected:
            messagebox.showinfo("No selection", "Select files first."); return
        path = filedialog.asksaveasfilename(
            defaultextension=".zip",
            filetypes=[("ZIP files", "*.zip")],
            initialfile=f"{self.dev.label}_{datetime.now().strftime('%Y%m%d_%H%M%S')}.zip",
            parent=self.pop)
        if not path: return
        try:
            with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
                for fp in self._selected:
                    z.write(fp, arcname=os.path.basename(fp))
            self.app.toast.show(f"Saved {len(self._selected)} files", "ok")
        except Exception as e:
            messagebox.showerror("ZIP error", str(e))

    def _clear_esp_memory_safe(self):
        """v3.16.3: refuse Clear ESP32 Memory during recording — would
        destroy the active log file mid-write and crash the recording."""
        if self.dev and self.dev.is_logging:
            messagebox.showwarning(
                "Recording in progress",
                "Cannot clear ESP32 memory while recording is active.\n\n"
                "Stop the recording first, then clear memory.\n"
                f"Active file: {os.path.basename(self.dev.current_log_path or '?')}")
            return
        self.app.clear_esp_log(self.mac)

    def _update_dangerous_buttons(self):
        """v3.16.3: gray-out Delete Selected and Clear ESP32 Memory while
        recording is active so the user has unambiguous visual feedback
        that destructive actions are off-limits during a live recording."""
        try:
            if not self.pop.winfo_exists(): return
        except Exception: return
        is_rec = bool(self.dev and self.dev.is_logging)
        # Disabled palette (theme-aware muted gray).
        disabled_bg = T.get("card2", "#2a2a2a")
        disabled_fg = T.get("sub",   "#888")
        # Active palette = "danger" style.
        is_dark = T.get("name") != "light"
        active_bg = T["red"]
        active_fg = T["bg"] if is_dark else "#ffffff"
        for btn in (getattr(self, "_del_btn", None),
                    getattr(self, "_clear_btn", None)):
            if btn is None: continue
            try:
                if is_rec:
                    btn.configure(bg=disabled_bg, fg=disabled_fg)
                    btn.configure(cursor="")
                else:
                    btn.configure(bg=active_bg, fg=active_fg)
                    btn.configure(cursor="hand2")
            except Exception: pass

    def _delete_selected(self):
        # v3.16.3: refuse delete entirely while recording is active.
        if self.dev and self.dev.is_logging:
            messagebox.showwarning(
                "Recording in progress",
                "File deletion is disabled while recording is active.\n\n"
                "Stop the recording first, then delete files.")
            return
        # defense-in-depth — never let the active recording file be
        # deleted, even if it somehow ended up in the selection.
        locked = getattr(self, "_locked_file", None)
        if locked and locked in self._selected:
            self._selected.discard(locked)
        if not self._selected:
            messagebox.showinfo("No selection", "Select files first."); return
        if not messagebox.askyesno("Delete?",
            f"Delete {len(self._selected)} file(s) permanently?"):
            return
        for fp in list(self._selected):
            try: os.remove(fp)
            except Exception as e: self.app.log(f"[ERR] delete {fp}: {e}", "err")
        self._selected.clear()
        self._refresh_file_list()
        self._update_sel_label()


# ===============================================================
#  STATISTICS VIEW (v3.16.10)
# ===============================================================
class StatisticsView:
    """Popup window shown after recording stops.
    Reads the just-finished CSV and presents:
      - time range (from .. to) and record count
      - average / min / max for Temperature, Air humidity, Soil humidity
      - color coding per user spec:
          RED   for values that breach the configured thresholds
          DARK GREEN for averages
          BLUE  for cold / minimum values
          normal text otherwise
      - a small table with every record (scrollable)
    """

    # dark-green that reads well on the dark theme background
    GREEN_DARK = "#15803d"
    GREEN_LITE = "#86efac"

    def __init__(self, app, mac, csv_path, label=None, started_at=None,
                 stopped_at=None):
        self.app       = app
        self.mac       = mac
        self.csv_path  = csv_path
        self.label     = label or (
            app.devices.get(mac).label if mac in app.devices else "?")
        self.started_at = started_at
        self.stopped_at = stopped_at or datetime.now()

        self.rows = []
        self._load_csv()

        self.pop = tk.Toplevel(app.root)
        self.pop.title(f"Recording statistics — {self.label}")
        self.pop.configure(bg=T["bg"])
        self.pop.resizable(True, True)
        center_popup(self.pop, 760, 640, app.root)
        self.pop.minsize(640, 480)

        self._build_ui()

    # ---------------- CSV LOAD ----------------
    def _load_csv(self):
        """Parse the CSV.  Each row -> (datetime, t, h, s)."""
        self.rows = []
        if not self.csv_path or not os.path.exists(self.csv_path):
            return
        try:
            with open(self.csv_path, "r", encoding="utf-8-sig",
                      newline="") as f:
                rdr = csv.reader(f, delimiter=";")
                header_seen = False
                for r in rdr:
                    if not r or len(r) < 4:
                        continue
                    if not header_seen:
                        header_seen = True
                        # skip the header row
                        if not r[0].replace("-", "").replace(":", "")\
                                  .replace(" ", "").isdigit():
                            continue
                    try:
                        ts_raw = r[0].strip()
                        dt = None
                        for fmt in ("%Y-%m-%d %H:%M:%S",
                                    "%Y-%m-%d %H:%M",
                                    "%d.%m.%Y %H:%M:%S"):
                            try:
                                dt = datetime.strptime(ts_raw, fmt)
                                break
                            except Exception:
                                pass
                        t = float(r[1]) if r[1] not in ("", "-", "--") else None
                        h = float(r[2]) if r[2] not in ("", "-", "--") else None
                        s = float(r[3]) if r[3] not in ("", "-", "--") else None
                        self.rows.append((dt, t, h, s))
                    except Exception:
                        continue
        except Exception as e:
            try: self.app.log(f"[STATS] CSV read error: {e}", "err")
            except Exception: pass

    # ---------------- HELPERS ----------------
    def _thresholds(self):
        """Return dict of (low, high, low_enabled, high_enabled) per metric.
        Falls back to firmware defaults when not configured."""
        s = self.app.settings
        return {
            "temp": (
                s.get("alert_temp_low",  16.0),
                s.get("alert_temp_high", 35.0),
                bool(s.get("alert_temp_low_enabled")),
                bool(s.get("alert_temp_high_enabled")),
            ),
            "hum": (
                s.get("alert_hum_low",  30.0),
                s.get("alert_hum_high", 70.0),
                bool(s.get("alert_hum_low_enabled")),
                bool(s.get("alert_hum_high_enabled")),
            ),
            "soil": (
                s.get("alert_soil_low",  20.0),
                s.get("alert_soil_high", 90.0),
                bool(s.get("alert_soil_low_enabled")),
                bool(s.get("alert_soil_high_enabled")),
            ),
        }

    def _breach(self, metric, val):
        if val is None: return False
        lo, hi, lo_en, hi_en = self._thresholds()[metric]
        try:
            if lo_en and val < lo: return True
            if hi_en and val > hi: return True
        except Exception: pass
        return False

    def _color_for(self, kind, metric, val):
        """kind in {'min','max','avg'}.  Returns colour per user spec."""
        if val is None: return T["sub"]
        if self._breach(metric, val):
            return T["red"]
        if kind == "avg":
            return self.GREEN_DARK
        if kind == "min":
            return T["blue"]
        # max — neutral text
        return T["text"]

    @staticmethod
    def _fmt(v, suffix=""):
        return "—" if v is None else f"{v:.1f}{suffix}"

    @staticmethod
    def _stats(vals):
        clean = [v for v in vals if v is not None]
        if not clean:
            return (None, None, None)
        return (min(clean), max(clean), sum(clean) / len(clean))

    # ---------------- UI ----------------
    def _build_ui(self):
        title_font = ("Helvetica", 18, "bold")
        sub_font   = ("Helvetica", 10)
        big_num    = ("Helvetica", 22, "bold")
        sml_num    = ("Helvetica", 14, "bold")

        top = mkframe(self.pop, bg=T["bg"])
        top.pack(fill="both", expand=True, padx=14, pady=12)

        # -------- header --------
        head = mkframe(top, bg=T["bg"]); head.pack(fill="x")
        tk.Label(head, text=f"📊  Recording finished",
                 fg=T["text"], bg=T["bg"], font=title_font
                 ).pack(side="left")
        tk.Label(head, text=f"   {self.label}",
                 fg=T["accent"], bg=T["bg"], font=title_font
                 ).pack(side="left")

        # time range
        if self.rows:
            t_from = self.rows[0][0]
            t_to   = self.rows[-1][0]
        else:
            t_from = self.started_at
            t_to   = self.stopped_at

        def _fmt_dt(d):
            return d.strftime("%Y-%m-%d %H:%M:%S") if d else "—"

        rng = mkframe(top, bg=T["bg"]); rng.pack(fill="x", pady=(8, 4))
        tk.Label(rng, text=f"From  {_fmt_dt(t_from)}",
                 fg=T["sub"], bg=T["bg"], font=sub_font).pack(side="left")
        tk.Label(rng, text=f"   →   {_fmt_dt(t_to)}",
                 fg=T["sub"], bg=T["bg"], font=sub_font).pack(side="left")

        # duration + sample count
        dur_txt = "—"
        if t_from and t_to:
            secs = int((t_to - t_from).total_seconds())
            h_, rem = divmod(secs, 3600)
            m_, s_ = divmod(rem, 60)
            dur_txt = (f"{h_}h {m_}m {s_}s" if h_
                       else (f"{m_}m {s_}s" if m_ else f"{s_}s"))
        info = mkframe(top, bg=T["bg"]); info.pack(fill="x", pady=(0, 10))
        tk.Label(info, text=f"Duration: {dur_txt}",
                 fg=T["sub"], bg=T["bg"], font=sub_font).pack(side="left")
        tk.Label(info, text=f"     Records: {len(self.rows)}",
                 fg=T["sub"], bg=T["bg"], font=sub_font).pack(side="left")
        if self.csv_path:
            tk.Label(info, text=f"     {os.path.basename(self.csv_path)}",
                     fg=T["sub"], bg=T["bg"], font=sub_font
                     ).pack(side="left")

        # -------- per-metric cards --------
        cards = mkframe(top, bg=T["bg"])
        cards.pack(fill="x", pady=(4, 8))

        temps = [r[1] for r in self.rows]
        hums  = [r[2] for r in self.rows]
        soils = [r[3] for r in self.rows]

        metrics = [
            ("Temperature",   "temp", "°C", temps),
            ("Air humidity",  "hum",  "%",  hums),
            ("Soil humidity", "soil", "%",  soils),
        ]
        for i, (title, key, suff, vals) in enumerate(metrics):
            mn, mx, avg = self._stats(vals)
            card = tk.Frame(cards, bg=T["card"], bd=0,
                            highlightthickness=1,
                            highlightbackground=T["border"])
            card.grid(row=0, column=i, padx=6, sticky="nsew", ipadx=10,
                      ipady=10)
            cards.grid_columnconfigure(i, weight=1, uniform="met")

            tk.Label(card, text=title, fg=T["text"], bg=T["card"],
                     font=("Helvetica", 12, "bold")
                     ).grid(row=0, column=0, columnspan=2, pady=(0, 6),
                            sticky="w")

            # AVG — big number in dark green (or red if it itself breaches)
            tk.Label(card, text="AVG", fg=T["sub"], bg=T["card"],
                     font=sub_font).grid(row=1, column=0, sticky="w")
            tk.Label(card, text=self._fmt(avg, suff),
                     fg=self._color_for("avg", key, avg),
                     bg=T["card"], font=big_num
                     ).grid(row=2, column=0, columnspan=2, sticky="w")

            # MIN — blue (cold)
            tk.Label(card, text="MIN", fg=T["sub"], bg=T["card"],
                     font=sub_font).grid(row=3, column=0, sticky="w",
                                         pady=(8, 0))
            tk.Label(card, text=self._fmt(mn, suff),
                     fg=self._color_for("min", key, mn),
                     bg=T["card"], font=sml_num
                     ).grid(row=4, column=0, sticky="w")

            # MAX — neutral, red if breaching
            tk.Label(card, text="MAX", fg=T["sub"], bg=T["card"],
                     font=sub_font).grid(row=3, column=1, sticky="w",
                                         pady=(8, 0), padx=(20, 0))
            tk.Label(card, text=self._fmt(mx, suff),
                     fg=self._color_for("max", key, mx),
                     bg=T["card"], font=sml_num
                     ).grid(row=4, column=1, sticky="w", padx=(20, 0))

        # -------- thresholds line --------
        thr = self._thresholds()
        thr_parts = []
        for label, key, suff in (("T", "temp", "°C"),
                                 ("H", "hum",  "%"),
                                 ("S", "soil", "%")):
            lo, hi, lo_en, hi_en = thr[key]
            piece = f"{label}: "
            piece += f"{lo:.0f}{suff}" if lo_en else "—"
            piece += " / "
            piece += f"{hi:.0f}{suff}" if hi_en else "—"
            thr_parts.append(piece)
        thr_lbl = tk.Label(top,
                           text="Thresholds (low / high):  " +
                                "    ".join(thr_parts),
                           fg=T["sub"], bg=T["bg"], font=sub_font)
        thr_lbl.pack(anchor="w", pady=(2, 4))

        # legend
        leg = mkframe(top, bg=T["bg"]); leg.pack(anchor="w", pady=(0, 8))
        def _dot(txt, color):
            tk.Label(leg, text="●", fg=color, bg=T["bg"],
                     font=("Helvetica", 12, "bold")).pack(side="left")
            tk.Label(leg, text=f" {txt}   ",
                     fg=T["sub"], bg=T["bg"], font=sub_font
                     ).pack(side="left")
        _dot("Average",       self.GREEN_DARK)
        _dot("Minimum (cold)", T["blue"])
        _dot("Threshold breach", T["red"])

        # -------- detail table --------
        det_hd = tk.Label(top, text="Detailed records",
                          fg=T["text"], bg=T["bg"],
                          font=("Helvetica", 12, "bold"))
        det_hd.pack(anchor="w", pady=(2, 4))

        tbl_wrap = tk.Frame(top, bg=T["card"], bd=0,
                            highlightthickness=1,
                            highlightbackground=T["border"])
        tbl_wrap.pack(fill="both", expand=True)

        cols = ("dt", "t", "h", "s")
        # Use ttk.Treeview with a small style tweak so the dark theme works.
        style = ttk.Style()
        try:
            style.configure("Stats.Treeview",
                            background=T["card"],
                            fieldbackground=T["card"],
                            foreground=T["text"],
                            rowheight=22,
                            borderwidth=0)
            style.configure("Stats.Treeview.Heading",
                            background=T["bg"],
                            foreground=T["text"],
                            font=("Helvetica", 10, "bold"))
            style.map("Stats.Treeview",
                      background=[("selected", T["accent"])],
                      foreground=[("selected", "#ffffff")])
        except Exception:
            pass

        tree = ttk.Treeview(tbl_wrap, columns=cols, show="headings",
                            height=10, style="Stats.Treeview")
        tree.heading("dt", text="DateTime")
        tree.heading("t",  text="T (°C)")
        tree.heading("h",  text="Air %")
        tree.heading("s",  text="Soil %")
        tree.column("dt", width=170, anchor="w")
        tree.column("t",  width=100, anchor="center")
        tree.column("h",  width=100, anchor="center")
        tree.column("s",  width=100, anchor="center")

        # Tag rows that contain any breached metric so they pop in red.
        tree.tag_configure("breach", foreground=T["red"])
        tree.tag_configure("ok",     foreground=T["text"])

        for dt, t, h, s in self.rows:
            tag = "ok"
            if (self._breach("temp", t) or
                self._breach("hum",  h) or
                self._breach("soil", s)):
                tag = "breach"
            tree.insert("", "end", values=(
                dt.strftime("%Y-%m-%d %H:%M:%S") if dt else "—",
                self._fmt(t, ""), self._fmt(h, ""), self._fmt(s, "")),
                tags=(tag,))

        vsb = ttk.Scrollbar(tbl_wrap, orient="vertical",
                            command=tree.yview)
        tree.configure(yscrollcommand=vsb.set)
        tree.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")

        # -------- footer buttons --------
        btns = mkframe(top, bg=T["bg"])
        btns.pack(fill="x", pady=(10, 0))
        mkbtn(btns, "Open CSV folder",
              command=self._open_folder, style="ghost",
              pady=6, padx=14).pack(side="left")
        mkbtn(btns, "Close",
              command=self.pop.destroy, style="primary",
              pady=6, padx=20).pack(side="right")

    def _open_folder(self):
        if not self.csv_path:
            return
        folder = os.path.dirname(self.csv_path)
        try:
            if IS_MAC:
                os.system(f'open "{folder}"')
            elif IS_WIN:
                os.startfile(folder)
            else:
                os.system(f'xdg-open "{folder}"')
        except Exception as e:
            try: self.app.log(f"[STATS] open folder err: {e}", "err")
            except Exception: pass


# ===============================================================
#  MAIN APP
# ===============================================================
class ESP32Monitor:
    def __init__(self, root):
        self.root = root
        self.root.title(f"ESP32 Monitor {APP_VERSION}")
        self.root.geometry("1540x860")
        self.root.minsize(1240, 700)
        self.root.configure(bg=T["bg"])

        self.settings = load_settings()
        saved = self.settings.get("target_names", [])
        if saved:
            TARGET_NAMES.clear(); TARGET_NAMES.update(saved)

        try:
            self._script_dir = os.path.dirname(os.path.abspath(__file__))
        except NameError:
            self._script_dir = os.getcwd()

        self.log_dir        = os.path.join(self._script_dir, "log")
        self.separately_dir = os.path.join(self.log_dir, "Separately")
        self.database_path  = os.path.join(self.log_dir, "database.csv")
        os.makedirs(self.log_dir, exist_ok=True)
        os.makedirs(self.separately_dir, exist_ok=True)

        self.devices = {}
        self._connecting = set()
        self._color_idx    = 0
        self._device_cache = {}
        self.scan_active   = False
        self._card_widgets = {}

        self.alert_mgr = AlertManager(self)
        self.toast     = ToastManager(root)
        # v3.16.11: centralised animation scheduler — number tweens,
        # colour crossfades, pulsing, fresh-data flash.
        self.anim = Animator(root)

        self._last_dl_time   = {}
        self._last_sync_time = None
        self._connect_time   = {}
        self._was_withdrawn  = False

        self.active_tab  = 0
        self.tab_frames  = []
        self.tab_macs    = []
        self.graph_tab   = {}
        self.zoom_level  = {}
        self.pan_offset  = {}

        # v3.12.3: broadcast (passive 0xFFFF mfg) history per plate.
        # Memory-only (NEVER persisted to disk - not saved as CSV).
        # Keys: plate MAC address.  Values: list[(epoch_seconds, T, H, S)].
        # Rendered on the DS-sleeping card mini-chart and (when device is
        # also connected) appended to dev.data_queue for the main graph.
        self._bcast_history = {}
        # Per-card widget refs for the live "last seen Ns ago" counter.
        # Populated by _render_ds_card; consumed by _update_counters.
        self._ds_card_widgets = {}

        self._build_gui()

        # v3.13.4: pre-create ghost devices for plates that were sleeping
        # in the previous session. This eliminates the "old DS-card with
        # mini-graph in sidebar" flash for the first 1-2 minutes while
        # waiting for the first broadcast — instead the new connected-style
        # card with the main-tab is shown from the start, just with "--"
        # values until the first broadcast arrives.
        try:
            self._promote_persisted_ds_to_ghosts()
        except Exception as _e:
            try: self.log(f"[INIT] ghost pre-create error: {_e}", "warn")
            except Exception: pass

        self.loop = asyncio.new_event_loop()
        self.thread = threading.Thread(
            target=lambda: self.loop.run_forever(), daemon=True)
        self.thread.start()

        # Periodic ticks.
        self._graph_tick()
        self._timeout_tick()
        self._statusbar_tick()
        self._tab_status_tick()
        # Spec point 9: periodic STATUS poll every 10 seconds while connected.
        self.root.after(10_000, self._status_poll_tick)
        # v3.12.3: 1-second tick that refreshes "last seen Ns ago" labels
        # on all DS / broadcast cards.
        self.root.after(1000, self._update_counters)
        # v3.16.3: pulsing dot animation for connected/recording status
        # badges so the user can visually confirm a live BLE connection.
        self._pulse_phase = True
        self.root.after(600, self._pulse_status_badges)

        self.root.protocol("WM_DELETE_WINDOW", self._on_close)
        self._poll_window()

        # v3.13.0: macOS minimize/Dock-restore fix.
        # When the user clicks the yellow minimize button or sends the window
        # to the Dock, tkinter on macOS sometimes loses the window so it
        # cannot be reopened. The hooks below ensure:
        #   1. ::tk::mac::ReopenApplication — clicking the Dock icon while the
        #      app is hidden brings the window back.
        #   2. <Map> event — when the OS un-minimizes our window, force-show
        #      and lift it (with a 50ms topmost-flicker for reliability).
        #   3. Cmd+M minimize hotkey is forwarded to the standard iconify().
        if IS_MAC:
            try:
                self.root.createcommand(
                    "::tk::mac::ReopenApplication",
                    lambda: (self.root.deiconify(), self.root.lift(),
                             self.root.focus_force()))
            except Exception:
                pass
            def _on_root_map(event):
                try:
                    if event.widget is self.root:
                        self.root.deiconify()
                        self.root.lift()
                        self.root.update_idletasks()
                        self.root.attributes("-topmost", True)
                        self.root.after(
                            50, lambda: self.root.attributes("-topmost", False))
                except Exception:
                    pass
            self.root.bind("<Map>", _on_root_map)
            self.root.bind_all(
                "<Command-m>", lambda e: self.root.iconify())

        # v3.13.0: 1.5Hz blink tick for "BROADCAST DATA" status indicator.
        self.root.after(700, self._blink_broadcast_status)

        self.log(f"ESP32 Monitor {APP_VERSION} ready - recording on ESP32")
        self.log(f"  Theme: {T.get('name', 'dark')}  -  Targets: {', '.join(sorted(TARGET_NAMES))}")
        if self.settings.get("auto_connect"):
            self.root.after(500, self.start_scan)

    # ------------------ GUI ------------------
    def _build_gui(self):
        self._build_topbar()
        body = mkframe(self.root, bg=T["bg"]); body.pack(fill="both", expand=True)
        self._build_left_panel(body)
        right = mkframe(body, bg=T["bg"]); right.pack(side="left", fill="both", expand=True)
        self.content = mkframe(right, bg=T["bg"])
        self.content.pack(fill="both", expand=True, padx=(4, 8), pady=8)

        self.all_frame = mkframe(self.content, bg=T["bg"])
        mklabel(self.all_frame,
                text="No devices connected.\nPress Scan in the left panel.",
                fg=T["sub"], font=(FONT_FAMILY, 14), bg=T["bg"]).pack(expand=True)

        self._rebuild_tab_buttons()
        self._show_tab(0)
        self._build_statusbar()

    def _build_topbar(self):
        bar = tk.Frame(self.root, bg=T["panel"], height=48)
        bar.pack(fill="x"); bar.pack_propagate(False)
        c = tk.Canvas(bar, width=12, height=12, bg=T["panel"], highlightthickness=0)
        c.pack(side="left", padx=(16, 4), pady=18)
        c.create_oval(1, 1, 11, 11, fill=T["accent"], outline="")
        tk.Label(bar, text="ESP32", bg=T["panel"], fg=T["accent"],
                 font=(FONT_FAMILY, 14, "bold")).pack(side="left")
        tk.Label(bar, text=f" Monitor {APP_VERSION}", bg=T["panel"], fg=T["sub2"],
                 font=(FONT_FAMILY, 12)).pack(side="left")
        self.tab_bar = mkframe(bar, bg=T["panel"]); self.tab_bar.pack(side="left", padx=16)
        right = mkframe(bar, bg=T["panel"]); right.pack(side="right", padx=12)
        mkbtn(right, "Settings", self.open_settings, style="ghost", pady=8).pack(side="left", padx=3)
        mkbtn(right, "All Data", self.open_global_file_manager, style="ghost", pady=8).pack(side="left", padx=3)
        # v3.16.10: manual entry-point — opens a file picker, then StatisticsView.
        mkbtn(right, "Statistics", self.open_statistics_picker,
              style="ghost", pady=8).pack(side="left", padx=3)
        provider = self.settings.get("cloud_provider", "OneDrive")
        self._cloud_btn = mkbtn(right, f"Sync {provider}",
                                self.upload_to_onedrive, style="blue", pady=8)
        self._cloud_btn.pack(side="left", padx=3)

    def _refresh_cloud_btn(self):
        provider = self.settings.get("cloud_provider", "OneDrive")
        try: self._cloud_btn.configure(text=f"Sync {provider}")
        except Exception: pass

    def _build_left_panel(self, parent):
        self._left = tk.Frame(parent, bg=T["panel"], width=380)   # v3.16.35_II: wider sidebar (MAC/RSSI/log readable)
        self._left.pack(side="left", fill="y", padx=(8, 0), pady=8)
        self._left.pack_propagate(False)
        sb = self._left

        tk.Label(sb, text="BLE SCANNER", bg=T["panel"], fg=T["accent"],
                 font=(FONT_FAMILY, 8, "bold")).pack(anchor="w", padx=10, pady=(10, 4))
        scan_row = mkframe(sb, bg=T["panel"]); scan_row.pack(fill="x", padx=10, pady=(0, 4))
        # v3.16.0: bigger, more readable buttons. Scan takes most of the
        # row width, Stop is compact next to it. Both with extra padding
        # so they look like proper action buttons.
        self.scan_btn = mkbtn(scan_row, "Scan",
                              self.start_scan, style="primary",
                              pady=BTN_PADY + 4, padx=BTN_PADX + 4)
        self.scan_btn.pack(side="left", fill="x", expand=True, padx=(0, 6))
        self.stop_btn = mkbtn(scan_row, "Stop",
                              lambda: (self.stop_scan() if self.scan_active else None),
                              style="default",
                              pady=BTN_PADY + 4, padx=BTN_PADX + 4)
        self.stop_btn.pack(side="left")

        ac_row = mkframe(sb, bg=T["panel"]); ac_row.pack(fill="x", padx=10, pady=(0, 6))
        self.auto_var = tk.BooleanVar(value=self.settings.get("auto_connect", True))
        tk.Checkbutton(ac_row, text="Auto-connect targets",
                       variable=self.auto_var, bg=T["panel"], fg=T["sub2"],
                       selectcolor=T["accentd"], activebackground=T["panel"],
                       font=FONT_SM, cursor="hand2",
                       command=lambda: self.settings.update(
                           {"auto_connect": self.auto_var.get()})).pack(side="left")

        tk.Label(sb, text="Nearby:", bg=T["panel"], fg=T["sub"],
                 font=FONT_XS).pack(anchor="w", padx=10, pady=(2, 0))
        slw = tk.Frame(sb, bg=T["logbg"]); slw.pack(fill="x", padx=8, pady=(0, 4))
        sl_sb = tk.Scrollbar(slw); sl_sb.pack(side="right", fill="y")
        self.device_listbox = tk.Listbox(slw, bg=T["logbg"], fg=T["sub2"],
                                         font=FONT_MONO,
                                         selectbackground=T["accent"],
                                         selectforeground="#000",
                                         yscrollcommand=sl_sb.set,
                                         relief="flat", activestyle="none",
                                         borderwidth=0, highlightthickness=0,
                                         height=4, cursor="hand2")
        self.device_listbox.pack(side="left", fill="both", expand=True)
        sl_sb.config(command=self.device_listbox.yview)
        self.device_listbox.bind("<ButtonRelease-1>", self._on_scan_click)
        self._scan_results = []

        divider(sb, "h").pack(fill="x", padx=8, pady=6)

        # Boards panel - cards for each connected plate (and DS-sleeping ones).
        # v3.16.33: switched from scrollable canvas to PAGINATION — fewer
        # cards visible at once, but < 1/N > navigator clearly shows the
        # rest are available.  Three cards per page fits comfortably on a
        # standard MacBook sidebar without clipping the LOG section.
        tk.Label(sb, text="ESP32 BOARDS", bg=T["panel"], fg=T["accent"],
                 font=(FONT_FAMILY, 8, "bold")).pack(anchor="w",
                                                     padx=10, pady=(0, 4))
        # Plain frame, NO canvas / scrollbar.
        self._boards_frame = tk.Frame(sb, bg=T["panel"])
        self._boards_frame.pack(fill="x", padx=8)
        # Pagination footer (< X / Y >)
        self._boards_page = 0
        self._boards_per_page = 3
        page_row = tk.Frame(sb, bg=T["panel"])
        page_row.pack(fill="x", padx=8, pady=(2, 0))
        def _prev_page():
            if self._boards_page <= 0: return
            self._boards_page -= 1
            self._animate_page_flip(direction=-1)
            self._rebuild_boards()
        def _next_page():
            total = max(1, len(self.devices) + max(0,
                int(self.settings.get("max_boards", 4)) - len(self.devices)))
            pages = max(1, (total + self._boards_per_page - 1)
                            // self._boards_per_page)
            if self._boards_page >= pages - 1: return
            self._boards_page += 1
            self._animate_page_flip(direction=+1)
            self._rebuild_boards()
        self._boards_prev_btn = tk.Button(page_row, text="<", width=3,
                                          relief="flat", bd=0,
                                          bg=T["card2"], fg=T["text"],
                                          activebackground=T["accent"],
                                          activeforeground="#000",
                                          font=(FONT_FAMILY, 10),
                                          cursor="hand2", command=_prev_page)
        self._boards_next_btn = tk.Button(page_row, text=">", width=3,
                                          relief="flat", bd=0,
                                          bg=T["card2"], fg=T["text"],
                                          activebackground=T["accent"],
                                          activeforeground="#000",
                                          font=(FONT_FAMILY, 10),
                                          cursor="hand2", command=_next_page)
        self._boards_page_lbl = tk.Label(page_row, text="1/1",
                                         bg=T["panel"], fg=T["sub2"],
                                         font=(FONT_FAMILY, 10))
        self._boards_prev_btn.pack(side="left")
        self._boards_page_lbl.pack(side="left", expand=True)
        self._boards_next_btn.pack(side="right")
        self._rebuild_boards()

        divider(sb, "h").pack(fill="x", padx=8, pady=6)

        # v3.13.7: split log into Program Log and Broadcast Log tabs.
        # Visibility of each tab is controlled by settings checkboxes
        # (show_program_log / show_broadcast_log). The "Copy log" button
        # copies whichever tab is active.
        tk.Label(sb, text="LOG", bg=T["panel"], fg=T["accent"],
                 font=(FONT_FAMILY, 8, "bold")).pack(anchor="w", padx=10)
        # v3.16.11: split into pulsing dot + text so the dot can throb
        # independently while the text stays a stable accent colour.
        rec_row = mkframe(sb, bg=T["panel"])
        rec_row.pack(side="bottom", anchor="w", padx=10, pady=(0, 6))
        self.rec_dot_lbl = tk.Label(rec_row, text=" ",
                                    bg=T["panel"], fg=T["panel"],
                                    font=(FONT_FAMILY, 9, "bold"))
        self.rec_dot_lbl.pack(side="left")
        self.rec_status_lbl = mklabel(rec_row, text="No active recordings",
                                      fg=T["sub"], font=FONT_XS, bg=T["panel"])
        self.rec_status_lbl.pack(side="left")
        cr = mkframe(sb, bg=T["panel"])
        cr.pack(side="bottom", fill="x", padx=8, pady=(0, 4))
        mkbtn(cr, "Copy log", self.copy_log, style="ghost", pady=5).pack(side="right")
        if IS_MAC:
            mkbtn(cr, "Reset BLE", self.reset_macos_ble,
                  style="amber", pady=5).pack(side="right", padx=(0, 4))

        # Tab buttons row.
        self._log_tab_bar = mkframe(sb, bg=T["panel"])
        self._log_tab_bar.pack(fill="x", padx=8, pady=(0, 2))
        self._log_active_tab = "program"   # "program" | "broadcast"
        self._log_tab_btns = {}
        for key, lbl in [("program", "Program Log"),
                         ("broadcast", "Broadcast Log")]:
            b = tk.Label(self._log_tab_bar, text=lbl,
                         bg=T["card2"], fg=T["sub"],
                         font=(FONT_FAMILY, 8, "bold"),
                         padx=10, pady=4, cursor="hand2")
            b.pack(side="left", padx=(0, 2))
            b.bind("<Button-1>",
                   lambda e, k=key: self._switch_log_tab(k))
            self._log_tab_btns[key] = b

        # Two text widgets, only the active one is packed.
        self._log_wrap = tk.Frame(sb, bg=T["logbg"])
        self._log_wrap.pack(fill="both", expand=True, padx=8, pady=(2, 4))
        self._log_widgets = {}
        for key in ("program", "broadcast"):
            wrap = tk.Frame(self._log_wrap, bg=T["logbg"])
            sbb = tk.Scrollbar(wrap); sbb.pack(side="right", fill="y")
            txt = tk.Text(wrap, bg=T["logbg"], fg=T["logfg"],
                          font=(FONT_MONO_FAMILY, 9), relief="flat",
                          wrap="none", yscrollcommand=sbb.set,
                          highlightthickness=0, bd=0)
            txt.pack(side="left", fill="both", expand=True)
            txt.tag_config("warn", foreground=T["warn"])
            txt.tag_config("ok",   foreground=T["accent"])
            txt.tag_config("err",  foreground=T["red"])
            txt.tag_config("bcast",foreground=T["accent"])
            sbb.config(command=txt.yview)
            self._log_widgets[key] = (wrap, txt)
        # Backwards-compat: self.terminal points at the program tab
        # for any old code paths that reference it directly.
        self.terminal = self._log_widgets["program"][1]
        # Show initial tab.
        self._switch_log_tab(self._log_active_tab)

    # ------------------ BOARD CARDS ------------------
    def _animate_page_flip(self, direction=+1):
        """v3.16.35: visual feedback when paginating between groups of
        boards.  Flashes the page indicator label briefly through a few
        accent colours and pulses the just-clicked arrow button so the
        user sees the page actually changed."""
        try:
            lbl = getattr(self, "_boards_page_lbl", None)
            if lbl is None: return
            base_fg = T["sub2"]
            steps = [(T["accent"], (FONT_FAMILY, 11, "bold")),
                     (T["accent"], (FONT_FAMILY, 10, "bold")),
                     (base_fg,     (FONT_FAMILY, 10))]
            def apply(i):
                if i >= len(steps): return
                col, fnt = steps[i]
                try: lbl.configure(fg=col, font=fnt)
                except Exception: pass
                self.root.after(80, lambda: apply(i + 1))
            apply(0)
            # Pulse the relevant arrow button
            btn = (self._boards_next_btn if direction > 0
                   else self._boards_prev_btn)
            try:
                orig_bg = btn.cget("bg")
                btn.configure(bg=T["accent"])
                self.root.after(160, lambda: btn.configure(bg=orig_bg))
            except Exception: pass
        except Exception:
            pass

    def _fade_in_boards(self):
        """Quickly transition newly-rendered cards from a slightly lighter
        background to their normal esp_chip colour so the page change is
        visible.  Two-step colour interpolation is enough at ~80 ms each
        to read as smooth on macOS / Windows."""
        try:
            mid_bg = T["card2"]
            normal_bg = T["esp_chip"]
            children = list(self._boards_frame.winfo_children())
            def set_bg(color):
                for w in children:
                    try: w.configure(bg=color)
                    except Exception: pass
                    # also recolour inner Frames so the flash is uniform
                    try:
                        for c in w.winfo_children():
                            if isinstance(c, tk.Frame):
                                cur = c.cget("bg")
                                if cur in (mid_bg, normal_bg, T["esp_chip"]):
                                    c.configure(bg=color)
                    except Exception: pass
            set_bg(mid_bg)
            self.root.after(100, lambda: set_bg(normal_bg))
        except Exception:
            pass

    def _rebuild_boards(self):
        for w in self._boards_frame.winfo_children(): w.destroy()
        self._card_widgets.clear()
        try: self._ds_card_widgets.clear()
        except Exception: pass
        # v3.16.33: PAGINATION — build full virtual list (real devices +
        # placeholders), then render only the slice that fits the current
        # page.  Pagination footer < X/Y > updates accordingly.
        max_slots = int(self.settings.get("max_boards", 4))
        device_macs = list(self.devices.keys())
        empty_slots = max(0, max_slots - len(device_macs))
        # Build list of (kind, payload) entries: ("dev", mac) | ("empty", slot_num)
        slots = [("dev", m) for m in device_macs]
        for i in range(empty_slots):
            slots.append(("empty", i + 1 + len(device_macs)))
        # Empty-state fallback (max_boards=0 and no devices)
        if not slots:
            tk.Label(self._boards_frame, text="No boards connected",
                     bg=T["panel"], fg=T["sub"], font=FONT_XS).pack(pady=6)
            try: self._boards_page_lbl.configure(text="1/1")
            except Exception: pass
            return
        # Compute page index range
        per = max(1, int(getattr(self, "_boards_per_page", 3)))
        total_pages = max(1, (len(slots) + per - 1) // per)
        if self._boards_page >= total_pages:
            self._boards_page = total_pages - 1
        page_start = self._boards_page * per
        page_end   = page_start + per
        page_slots = slots[page_start:page_end]
        # Render
        for kind, payload in page_slots:
            if kind == "dev":
                self._build_board_card(payload)
            else:
                self._build_placeholder_card(payload)
        # Update pagination label and arrow states
        try:
            self._boards_page_lbl.configure(
                text=f"{self._boards_page + 1}/{total_pages}")
            self._boards_prev_btn.configure(
                state=("normal" if self._boards_page > 0 else "disabled"))
            self._boards_next_btn.configure(
                state=("normal" if self._boards_page < total_pages - 1 else "disabled"))
        except Exception:
            pass
        # v3.16.35: quick fade-in so paging feels animated rather than abrupt
        try: self._fade_in_boards()
        except Exception: pass
        # v3.16.26: after destroying + rebuilding every card the new
        # _board_temp/hum/soil AnimatedNumber widgets sit on "--" until
        # the next broadcast.  For DS plates with 1-min+ intervals that
        # means up to a minute of blank data in the sidebar even though
        # the main tab still shows live values.  Replay the most recent
        # T/H/S from each device's data_queue so the card is correct
        # immediately after rebuild.
        for mac, dev in self.devices.items():
            try:
                dq = getattr(dev, "data_queue", None)
                if dq and len(dq) > 0:
                    last = dq[-1]
                    # data_queue rows are (ts_str, t, h, s)
                    if len(last) >= 4:
                        self.root.after(50, lambda m=mac, t=last[1],
                                        h=last[2], s=last[3]:
                                        self._update_values(m, t, h, s))
            except Exception: pass

    def _render_ds_card(self, mac, info):
        """v3.13.0: Rich DS-card with big T/H/S values and live mini-chart.

        Card structure:
          [SLEEPING  S (XXXX)]                          [ DEEP SLEEP ]
          Recording since 14:23 - interval 1 min
          File: soil_test.csv
          T 28.4   H 43.8   S  0.0
          [BROADCAST] last seen 12s ago
          <mini-chart with 3 lines>

        Widget refs are stored in self._ds_card_widgets[mac] so that
        _update_ds_card_live(mac) can update values + redraw chart in-place
        on every broadcast — without destroying and recreating the card."""
        try:
            label = info.get("label", "Unknown")
            short = info.get("short_addr", mac[-5:].replace(":", ""))
            started = info.get("started_at", "?")
            interval = info.get("interval", "?")
            fname = info.get("filename", "")
            iv_label = next((l for l, v in INTERVAL_OPTIONS if v == interval),
                            f"{interval} s")
            card = tk.Frame(self._boards_frame, bg=T["card"],
                            padx=12, pady=8, cursor="hand2")
            card.pack(fill="x", padx=2, pady=3)
            # Header line.
            top = tk.Frame(card, bg=T["card"]); top.pack(fill="x")
            tk.Label(top, text=f"{label}  ({short})",
                     bg=T["card"], fg=T["amber"],
                     font=(FONT_FAMILY, 11, "bold"),
                     anchor="w").pack(side="left")
            tk.Label(top, text=" DEEP SLEEP ", bg=T["amber"], fg=T["card"],
                     font=(FONT_FAMILY, 8, "bold")).pack(side="right")
            # Meta line.
            tk.Label(card,
                     text=f"Recording since {started}  -  {iv_label}",
                     bg=T["card"], fg=T["sub2"], font=FONT_XS,
                     anchor="w").pack(fill="x", pady=(2, 0))
            if fname:
                tk.Label(card,
                         text=f"File: {os.path.basename(fname)}",
                         bg=T["card"], fg=T["sub2"], font=FONT_XS,
                         anchor="w").pack(fill="x")
            tk.Label(card,
                     text="Click card or press RESET on plate to reconnect",
                     bg=T["card"], fg=T["sub"], font=FONT_XS,
                     anchor="w").pack(fill="x")
            # Big live values row (T / H / S).
            values = tk.Frame(card, bg=T["card"])
            values.pack(fill="x", pady=(6, 2))
            t_v = info.get("last_temp")
            h_v = info.get("last_hum")
            s_v = info.get("last_soil")
            refs = {}
            for txt, key, val, col in [
                ("T", "t_lbl", t_v, T["red"]),
                ("H", "h_lbl", h_v, T["blue"]),
                ("S", "s_lbl", s_v, T["accent"]),
            ]:
                m = tk.Frame(values, bg=T["card"])
                m.pack(side="left", padx=(0, 14))
                tk.Label(m, text=txt, bg=T["card"], fg=T["sub"],
                         font=FONT_XS).pack(side="left", padx=(0, 3))
                vl = tk.Label(
                    m, text=(f"{val:.1f}" if val is not None else "--"),
                    bg=T["card"], fg=col,
                    font=(FONT_MONO_FAMILY, 14, "bold"))
                vl.pack(side="left")
                refs[key] = vl
            # Last-seen counter (updated by _update_counters every 1 sec).
            bcast_lbl = tk.Label(
                card, text="waiting for broadcast...",
                bg=T["card"], fg=T["sub"],
                font=(FONT_FAMILY, 9, "bold"),
                anchor="w")
            bcast_lbl.pack(fill="x", pady=(2, 0))
            refs["bcast_lbl"] = bcast_lbl
            # Mini-chart with refs so we can redraw in-place on each broadcast.
            try:
                hist = list(self._bcast_history.get(mac, []))
                chart_refs = self._build_ds_minichart(card, hist)
                if chart_refs:
                    refs.update(chart_refs)
            except Exception:
                pass
            # Click handler — manual wake.
            for w in (card, top, values):
                w.bind("<Button-1>",
                       lambda e, m=mac: self._manual_wake_ds(m))
            self._ds_card_widgets[mac] = refs
        except Exception as e:
            print(f"_render_ds_card error: {e}")

    def _build_ds_minichart(self, parent, hist):
        """v3.13.0: Build mini-chart and return widget refs for later in-place
        updates. Returns {} if not enough data, otherwise dict with figure /
        axis / canvas refs that _update_ds_card_live can use."""
        try:
            # 2.4" wide so it fits the 275px-wide sidebar comfortably.
            mini_fig = Figure(figsize=(2.4, 1.1), facecolor=T["plot_bg"])
            ax = mini_fig.add_subplot(111, facecolor=T["plot_face"])
            self._style_ax(ax, mini_fig)
            ax.tick_params(labelsize=6)
            if hist and len(hist) >= 2:
                xs = list(range(len(hist)))
                ax.plot(xs, [p[1] for p in hist], color=T["red"],
                        linewidth=1.0, alpha=0.9)
                ax.plot(xs, [p[2] for p in hist], color=T["blue"],
                        linewidth=1.0, alpha=0.9)
                ax.plot(xs, [p[3] for p in hist], color=T["accent"],
                        linewidth=1.0, alpha=0.9)
            mini_fig.tight_layout(pad=0.4)
            cv = FigureCanvasTkAgg(mini_fig, master=parent)
            cv.get_tk_widget().pack(fill="x", pady=(4, 0))
            cv.draw()
            return {"mini_fig": mini_fig, "mini_ax": ax, "mini_canvas": cv}
        except Exception:
            return {}

    def _refresh_status_indicator(self, mac):
        """v3.13.0: Update the LIVE/BROADCAST status strip above the graph
        for a given device tab. Called on every broadcast / connect /
        disconnect event."""
        dev = self.devices.get(mac)
        if not dev: return
        lbl = getattr(dev, "_status_indicator", None)
        if lbl is None: return
        try:
            if dev.broadcast_only:
                # v3.13.13: until we receive an actual broadcast in this
                # session, don't claim ANY status — values shown could be
                # stale from saved settings. Show neutral "awaiting" text
                # so the user knows the plate hasn't been heard from yet.
                if not getattr(dev, "_has_first_bcast", False):
                    txt = ("AWAITING FIRST BROADCAST  -  no data received "
                           "from plate yet (plate may be sleeping or out "
                           "of range)")
                    lbl.configure(text=txt, bg=T["card2"], fg=T["sub"])
                    return
                age_txt = "—"
                ls = getattr(dev, "_last_bcast_ts", None)
                if ls:
                    delta = max(0, int(time.time() - ls))
                    if delta < 60:
                        age_txt = f"{delta}s"
                    elif delta < 3600:
                        age_txt = f"{delta // 60}m {delta % 60}s"
                    else:
                        age_txt = f"{delta // 3600}h"
                if getattr(dev, "is_logging", False):
                    iv = dev.remote_interval or 0
                    iv_label = next((l for l, v in INTERVAL_OPTIONS
                                     if v == iv), f"{iv}s" if iv else "?")
                    rec_txt = f"RECORDING every {iv_label}"
                else:
                    rec_txt = "NOT recording"
                txt = (f"BROADCAST DATA  -  Deep Sleep  -  {rec_txt}  -  "
                       f"last received {age_txt} ago")
                lbl.configure(text=txt, bg=T["amberd"], fg=T["amber"])
            elif dev.connected:
                if getattr(dev, "is_logging", False):
                    iv = dev.remote_interval or 0
                    iv_label = next((l for l, v in INTERVAL_OPTIONS
                                     if v == iv), f"{iv}s" if iv else "?")
                    rec_txt = f"RECORDING every {iv_label}"
                else:
                    rec_txt = "not recording"
                txt = (f"LIVE - CONNECTED  -  {rec_txt}  -  "
                       "real-time data via BLE")
                lbl.configure(text=txt, bg=T["accentd"], fg=T["accent"])
            else:
                lbl.configure(text="DISCONNECTED",
                              bg=T["redd"], fg=T["red"])
        except Exception:
            pass

    def _blink_broadcast_status(self):
        """v3.13.0: Blink "BROADCAST DATA" indicator (~1.5 Hz) for
        broadcast-only devices, so the user instantly sees they are NOT
        live-connected. Also re-renders the "Ns ago" counter, and (since
        v3.13.9) blinks the red REC dot for any plate currently
        recording."""
        try:
            for mac, dev in list(self.devices.items()):
                lbl = getattr(dev, "_status_indicator", None)
                phase = getattr(dev, "_status_blink_phase", 0) ^ 1
                setattr(dev, "_status_blink_phase", phase)
                # v3.13.13: only blink + animate when we've actually heard
                # from the plate in this session. Until then, leave the
                # static "AWAITING" indicator alone.
                if (lbl is not None and dev.broadcast_only
                        and getattr(dev, "_has_first_bcast", False)):
                    self._refresh_status_indicator(mac)
                    try:
                        if phase:
                            lbl.configure(bg=T["amber"], fg=T["card"])
                        else:
                            lbl.configure(bg=T["amberd"], fg=T["amber"])
                    except Exception: pass
                # v3.13.9: blink the recording-dot in the sidebar card.
                rec_dot = getattr(dev, "_rec_dot", None)
                if rec_dot is not None:
                    try:
                        # v3.13.13: don't claim "recording" or "not
                        # recording" until first broadcast confirms.
                        if not getattr(dev, "_has_first_bcast", False) \
                                and dev.broadcast_only:
                            rec_dot.configure(fg=T["sub2"])
                        elif getattr(dev, "is_logging", False):
                            rec_dot.configure(
                                fg=T["red"] if phase else T["redd"])
                        else:
                            rec_dot.configure(fg=T["sub"])
                    except Exception: pass
        except Exception: pass
        try: self.root.after(700, self._blink_broadcast_status)
        except Exception: pass

    def _broadcast_csv_path(self, dev):
        """v3.13.14: path to the persistent broadcast log for one plate.
        Stored next to the regular CSV-from-plate logs so OneDrive sync
        picks it up automatically. One file per plate, accumulating
        everything we receive from broadcasts forever."""
        try:
            base = self.settings.get("onedrive_folder", "").strip()
            log_folder = (os.path.join(base, "LOG") if base
                          and os.path.isdir(base) else self.log_dir)
            os.makedirs(log_folder, exist_ok=True)
            label = (dev.label or dev.name or dev.short_addr).replace(
                " ", "_")
            return os.path.join(log_folder, f"{label}_broadcast.csv")
        except Exception:
            return None

    def _append_broadcast_csv(self, dev, ts_str, t, h, s):
        """Append one broadcast point to the persistent CSV. Creates the
        file with a header if it doesn't exist yet."""
        if not self.settings.get("save_broadcast_csv", True):
            return
        path = self._broadcast_csv_path(dev)
        if not path: return
        try:
            need_header = not os.path.exists(path)
            full_dt = datetime.now().strftime("%d.%m.%Y %H:%M:%S")
            label = dev.label or dev.short_addr
            with open(path, "a", newline="", encoding="utf-8-sig") as f:
                w = csv.writer(f, delimiter=";")
                if need_header:
                    w.writerow(["DateTime", "Temp", "Air Humidity",
                                "Soil Humidity", "Device", "Source"])
                w.writerow([full_dt, f"{t:.1f}", f"{h:.1f}",
                            f"{s:.1f}", label, "broadcast"])
        except Exception as _e:
            try: dbg(f"[BCAST-CSV] {dev.label} append err: {_e}")
            except Exception: pass

    def _load_broadcast_csv(self, dev):
        """On ghost creation, load the existing broadcast CSV into the
        in-memory data_queue so the graph shows history right away."""
        path = self._broadcast_csv_path(dev)
        if not path or not os.path.exists(path): return
        try:
            max_load = int(self.settings.get(
                "broadcast_csv_max_load", 1000))
            rows = []
            with open(path, "r", encoding="utf-8-sig") as f:
                reader = csv.reader(f, delimiter=";")
                next(reader, None)  # skip header
                for row in reader:
                    if len(row) < 4: continue
                    try:
                        # Use the time portion as the in-memory ts label.
                        dt_str = (row[0] or "").strip()
                        ts_short = (dt_str.split(" ", 1)[1]
                                    if " " in dt_str else dt_str)
                        rows.append((ts_short,
                                     float(row[1]),
                                     float(row[2]),
                                     float(row[3])))
                    except Exception: continue
            # Keep only the last max_load points.
            if len(rows) > max_load:
                rows = rows[-max_load:]
            for r in rows:
                dev.data_queue.append(r)
            try:
                self.log(f"[{dev.label}] Loaded {len(rows)} broadcast "
                         f"points from CSV", "ok")
            except Exception: pass
        except Exception as _e:
            try: dbg(f"[BCAST-CSV] {dev.label} load err: {_e}")
            except Exception: pass

    def _show_ds_disconnected_help(self, mac):
        """v3.13.5: full instructional popup for when the user tries to
        interact with a plate that's currently in Deep Sleep. Replaces the
        simple toast — gives explicit step-by-step instructions on how to
        wake the plate so commands can actually be sent."""
        dev = self.devices.get(mac)
        label = dev.label if dev else "the plate"
        ds_info = self.settings.get(
            "deep_sleep_assignments", {}).get(mac, {}) or {}
        iv = ds_info.get("interval", "?")
        iv_label = next((l for l, v in INTERVAL_OPTIONS if v == iv),
                        f"{iv}s")
        recording_now = bool(getattr(dev, "is_logging", False))
        status_line = ("Plate is currently RECORDING into its on-board "
                       f"file (interval: {iv_label})." if recording_now
                       else f"Plate is in Deep Sleep (interval: {iv_label}).")
        msg = (
            f"{label} is in Deep Sleep mode.\n\n"
            f"{status_line}\n\n"
            "While in Deep Sleep, the plate cannot receive commands — its "
            "BLE radio only wakes for ~4 seconds every measurement cycle "
            "to broadcast the latest reading. To start/stop recording, "
            "change interval, download files, or send any other command, "
            "the plate must be in Normal mode.\n\n"
            "How to bring it back to Normal mode:\n"
            "  1. Walk over to the plate and press the physical RESET "
            "button on the ESP32 board.\n"
            "  2. Within 3 seconds the plate boots into a 3-minute "
            "recovery window with full BLE GATT — the auto-connect in "
            "this app will pick it up automatically.\n"
            "  3. The status indicator above the graph will switch from "
            "'BROADCAST DATA' (orange) to 'LIVE - CONNECTED' (green).\n"
            "  4. The Files / Record button will then become active and "
            "you can manage the plate normally.\n\n"
            "What you're seeing right now is passive broadcast data — the "
            "plate is healthy, recording (if it was set up to), and you "
            "can monitor T/H/S values + the graph in real time, but you "
            "cannot CONTROL it until you do step 1."
        )
        try:
            messagebox.showinfo(f"{label} - Deep Sleep mode", msg)
        except Exception:
            try: self.toast.show(
                f"{label}: press RESET on plate to interact", "warn")
            except Exception: pass

    def _promote_persisted_ds_to_ghosts(self):
        """v3.13.4: walk deep_sleep_assignments saved in settings and create
        a ghost DeviceState + tab for each one — BEFORE any broadcast
        arrives. Without this the user sees the old-style DS-cards with
        empty mini-graphs in the sidebar for the first 1-2 minutes after
        startup until the first broadcast triggers ghost creation.

        v3.16.1: also auto-prune entries older than 7 days. If the plate
        hasn't broadcast in a week, the entry is almost certainly stale
        (plate was reflashed, switched to Normal mode, or moved away)
        and is preventing auto-connect with the "(N sleeping, hidden)"
        UI behavior. Better to forget and let auto-connect re-discover.
        """
        ds = self.settings.get("deep_sleep_assignments", {}) or {}
        # Prune very stale entries.
        STALE_DAYS = 7
        try:
            now_t = time.time()
            stale_macs = []
            for mac, info in list(ds.items()):
                ls = info.get("last_seen_ts", 0) or 0
                if ls and (now_t - ls) > STALE_DAYS * 86400:
                    stale_macs.append(mac)
            for mac in stale_macs:
                ds.pop(mac, None)
                try: dbg(f"[DS-PRUNE] removed stale entry {mac}")
                except Exception: pass
            if stale_macs:
                self.settings["deep_sleep_assignments"] = ds
                save_settings(self.settings)
        except Exception: pass
        for mac, info in list(ds.items()):
            if mac in self.devices:
                continue  # already a real or ghost dev
            label = info.get("label") or "S"
            try:
                self._ensure_broadcast_device(mac, label)
                # Pre-fill cached last values if we have them.
                dev = self.devices.get(mac)
                if dev is not None:
                    t_v = info.get("last_temp")
                    h_v = info.get("last_hum")
                    s_v = info.get("last_soil")
                    if t_v is not None and h_v is not None and s_v is not None:
                        try:
                            self._update_values(mac, t_v, h_v, s_v)
                        except Exception: pass
                    # v3.13.9: do NOT pre-load _last_bcast_ts from saved
                    # settings. The saved timestamp is from the PREVIOUS
                    # session and would otherwise show "last received
                    # 55 minutes ago" before the first new broadcast
                    # arrives — confusing the user. Leave it None so the
                    # status indicator says "—" until a real broadcast
                    # comes in.
                    dev._last_bcast_ts = None
                    self._refresh_status_indicator(mac)
                    try: self._refresh_board_card(mac)
                    except Exception: pass
            except Exception as _e:
                try: dbg(f"[INIT] ghost-promote {mac} err: {_e}")
                except Exception: pass

    def _ensure_broadcast_device(self, mac, name):
        """v3.13.0: Get or create a 'ghost' DeviceState for a plate that's
        broadcasting in DS-cycle but isn't actively connected. The ghost
        gets a tab in the main view + entries in the boards sidebar, but
        never has a BleakClient — it just receives data via the 0xFFFF
        manufacturer-data adverts.

        Returns the DeviceState (real or ghost)."""
        dev = self.devices.get(mac)
        if dev is not None:
            return dev
        color = SLOT_COLORS[self._color_idx % len(SLOT_COLORS)]
        self._color_idx += 1
        dev = DeviceState(mac, name, color)
        dev.broadcast_only = True
        dev.connected = False
        dev.status_badge = "broadcast"
        dev._connect_done = True
        # Migrate label/room from saved settings if user named this plate.
        saved = self.settings.get("device_labels", {})
        if mac in saved:
            dev.label = saved[mac].get("label", name)
            dev.room  = saved[mac].get("room",  "")
        existing_labels = {d.label for d in self.devices.values()}
        if dev.label in existing_labels:
            dev.label = f"{name}-{dev.short_addr}"
        self.devices[mac] = dev
        # v3.13.14: load existing broadcast CSV (if any) into data_queue
        # so the graph shows accumulated history immediately.
        try:
            self._load_broadcast_csv(dev)
        except Exception: pass
        # Build the same tab UI as for connected plates — _add_device_tab
        # reads dev.data_queue, which we'll feed from broadcasts.
        try:
            self._add_device_tab(mac)
        except Exception as _e:
            try: self.log(f"[{name}] tab build error: {_e}", "err")
            except Exception: pass
        # Initial status indicator state.
        try: self._refresh_status_indicator(mac)
        except Exception: pass
        return dev

    def _update_ds_card_live(self, mac):
        """v3.13.0: In-place update of a DS-card on broadcast arrival.
        Updates T/H/S labels and redraws the mini-chart WITHOUT destroying
        the card (no flicker). Falls back to a full _rebuild_boards if the
        card hasn't been built yet (first time we see this MAC)."""
        try:
            refs = self._ds_card_widgets.get(mac)
            info = self.settings.get(
                "deep_sleep_assignments", {}).get(mac)
            if not refs or not info:
                # Card doesn't exist yet — full rebuild needed.
                self._rebuild_boards()
                return
            t_v = info.get("last_temp")
            h_v = info.get("last_hum")
            s_v = info.get("last_soil")
            for key, val in (("t_lbl", t_v), ("h_lbl", h_v), ("s_lbl", s_v)):
                lbl = refs.get(key)
                if lbl is not None and val is not None:
                    try: lbl.configure(text=f"{val:.1f}")
                    except Exception: pass
            # Brief "just received" flash on bcast_lbl. The 1-Hz counter
            # _update_counters() will overwrite it within 1 sec.
            blbl = refs.get("bcast_lbl")
            if blbl is not None:
                try: blbl.configure(text="[BROADCAST] just received",
                                     fg=T["accent"])
                except Exception: pass
            # Redraw mini-chart with updated history.
            ax = refs.get("mini_ax")
            cv = refs.get("mini_canvas")
            fig = refs.get("mini_fig")
            if ax is not None and cv is not None:
                try:
                    hist = list(self._bcast_history.get(mac, []))
                    if len(hist) >= 2:
                        ax.clear()
                        self._style_ax(ax, fig)
                        ax.tick_params(labelsize=6)
                        xs = list(range(len(hist)))
                        ax.plot(xs, [p[1] for p in hist], color=T["red"],
                                linewidth=1.0, alpha=0.9)
                        ax.plot(xs, [p[2] for p in hist], color=T["blue"],
                                linewidth=1.0, alpha=0.9)
                        ax.plot(xs, [p[3] for p in hist], color=T["accent"],
                                linewidth=1.0, alpha=0.9)
                        if fig is not None:
                            fig.tight_layout(pad=0.4)
                        cv.draw_idle()
                except Exception:
                    pass
        except Exception:
            pass

    def _manual_wake_ds(self, mac):
        """User clicked a sleeping card.  Remove from DS list - next advert
        from this address will be auto-connected by the scanner."""
        ds = self.settings.get("deep_sleep_assignments", {})
        info = ds.pop(mac, None)
        if info is None: return
        self.settings["deep_sleep_assignments"] = ds
        save_settings(self.settings)
        self.log(f"[{info.get('label','?')}] removed from DS - waiting for advert", "ok")
        self._rebuild_boards()
        if not self.scan_active:
            self.start_scan()

    def _build_placeholder_card(self, slot_number):
        """v3.16.35: compact placeholder card that mirrors the real device
        card layout (esp_chip background, gray accent bar, header line and
        single metrics row) but with dashes instead of values. Visually
        signals "empty slot" without screaming."""
        outer = tk.Frame(self._boards_frame, bg=T["esp_chip"], relief="flat")
        outer.pack(fill="x", pady=3)
        # Soft gray accent bar (vs. colored bar on real cards)
        tk.Frame(outer, bg=T["sub"], width=3).pack(side="left", fill="y")
        inner = tk.Frame(outer, bg=T["esp_chip"])
        inner.pack(side="left", fill="both", expand=True, padx=8, pady=6)
        # Header row: "Slot N" on the left, dim status indicator on the right
        top = tk.Frame(inner, bg=T["esp_chip"]); top.pack(fill="x")
        tk.Label(top, text=f"Slot {slot_number}",
                 bg=T["esp_chip"], fg=T["sub"],
                 font=(FONT_MONO_FAMILY, 9, "bold")).pack(side="left")
        tk.Label(top, text="○", bg=T["esp_chip"], fg=T["sub"],
                 font=(FONT_FAMILY, 9)).pack(side="right")
        # Status line — same position as MAC line on real cards
        tk.Label(inner, text="— ·  empty  · —",
                 bg=T["esp_chip"], fg=T["sub"],
                 font=(FONT_FAMILY, 9)).pack(anchor="w", pady=(2, 0))
        # Metrics row in real-card style:  "T —   H —   S —"
        metr = tk.Frame(inner, bg=T["esp_chip"]); metr.pack(anchor="w", pady=(2, 0))
        for letter in ("T", "H", "S"):
            tk.Label(metr, text=letter, bg=T["esp_chip"], fg=T["sub"],
                     font=(FONT_FAMILY, 10, "bold")).pack(side="left")
            tk.Label(metr, text="—", bg=T["esp_chip"], fg=T["sub"],
                     font=(FONT_FAMILY, 10, "bold")).pack(side="left",
                                                          padx=(2, 14))

    def _build_board_card(self, mac):
        dev = self.devices.get(mac)
        if not dev: return
        outer = tk.Frame(self._boards_frame, bg=T["esp_chip"],
                         cursor="hand2", relief="flat")
        outer.pack(fill="x", pady=3)
        tk.Frame(outer, bg=dev.color, width=3).pack(side="left", fill="y")
        inner = tk.Frame(outer, bg=T["esp_chip"], cursor="hand2")
        inner.pack(side="left", fill="x", expand=True, padx=6, pady=6)

        top = tk.Frame(inner, bg=T["esp_chip"]); top.pack(fill="x")
        # Label = name + last 5 of MAC.
        name_lbl = tk.Label(top, text=dev.display_label, bg=T["esp_chip"],
                            fg=T["text"],
                            font=(FONT_MONO_FAMILY, 9, "bold"),
                            cursor="hand2")
        name_lbl.pack(side="left")
        setattr(dev, "_board_name_lbl", name_lbl)
        # v3.16.9: rename moved to the main device tab header (next to the
        # large device name) so it's clearly visible. No pencil here.

        # v3.16.24: battery indicator — small phone-style bar + percent
        # + estimated time-left.  Only meaningful while recording; for
        # other states stays neutral / hidden.
        bat_frame = tk.Frame(top, bg=T["esp_chip"])
        bat_frame.pack(side="left", padx=(8, 0))
        bat_canvas = tk.Canvas(bat_frame, width=42, height=14,
                               bg=T["esp_chip"],
                               highlightthickness=0, bd=0)
        bat_canvas.pack(side="left")
        bat_pct_lbl = tk.Label(bat_frame, text="",
                               bg=T["esp_chip"], fg=T["sub2"],
                               font=(FONT_FAMILY, 8, "bold"))
        bat_pct_lbl.pack(side="left", padx=(4, 0))
        bat_left_lbl = tk.Label(bat_frame, text="",
                                bg=T["esp_chip"], fg=T["sub"],
                                font=(FONT_FAMILY, 8))
        bat_left_lbl.pack(side="left", padx=(4, 0))
        setattr(dev, "_bat_canvas",   bat_canvas)
        setattr(dev, "_bat_pct_lbl",  bat_pct_lbl)
        setattr(dev, "_bat_left_lbl", bat_left_lbl)

        # Status badge (live).
        badge_lbl = tk.Label(top, text=" CONNECTING ",
                             bg=T["amberd"], fg=T["amber"],
                             font=(FONT_FAMILY, 8, "bold"))
        badge_lbl.pack(side="right", padx=4)
        setattr(dev, "_badge_lbl", badge_lbl)

        # File / interval / power-mode line + recording dot (v3.13.9).
        info_row = tk.Frame(inner, bg=T["esp_chip"])
        info_row.pack(fill="x")
        rec_dot = tk.Label(info_row, text="*",
                           bg=T["esp_chip"], fg=T["sub"],
                           font=(FONT_FAMILY, 14, "bold"),
                           cursor="hand2")
        rec_dot.pack(side="left", padx=(0, 4))
        setattr(dev, "_rec_dot", rec_dot)
        info_lbl = tk.Label(info_row, text=dev.short_addr,
                            bg=T["esp_chip"], fg=T["sub"], font=FONT_XS, cursor="hand2",
                            anchor="w", justify="left")
        info_lbl.pack(side="left", fill="x", expand=True)
        setattr(dev, "_board_info_lbl", info_lbl)

        # Live values row.
        met = tk.Frame(inner, bg=T["esp_chip"]); met.pack(fill="x", pady=(2, 0))
        for txt, attr, col in [("T", "_board_temp", T["red"]),
                               ("H", "_board_hum",  T["blue"]),
                               ("S", "_board_soil", T["accent"])]:
            m = tk.Frame(met, bg=T["esp_chip"]); m.pack(side="left", padx=(0, 8))
            tk.Label(m, text=txt, bg=T["esp_chip"], fg=T["sub"],
                     font=FONT_XS).pack(side="left")
            # v3.16.12: animated, fixed-width number widget.
            vl = AnimatedNumber(m, width=58, height=16,
                                font=(FONT_MONO_FAMILY, 10, "bold"),
                                fg=col, bg=T["esp_chip"])
            vl.pack(side="left")
            vl.configure(text="--")
            setattr(dev, attr, vl)

        # v3.13.5: ghost-plates open the instructional help popup; live
        # plates open the recording-config popup as before.
        if not getattr(dev, "broadcast_only", False):
            for w in (outer, inner, top, met, info_lbl, name_lbl):
                w.bind("<Button-1>",
                       lambda e, m=mac: self._open_connect_popup(m))
        else:
            for w in (outer, inner, top, met, info_lbl, name_lbl):
                w.bind("<Button-1>",
                       lambda e, m=mac: self._show_ds_disconnected_help(m))
        self._card_widgets[mac] = {"outer": outer}
        self._refresh_board_card(mac)

    def _refresh_board_card(self, mac):
        """Update the live status badge + info line on the board card."""
        dev = self.devices.get(mac)
        if not dev: return
        badge_lbl = getattr(dev, "_badge_lbl", None)
        info_lbl  = getattr(dev, "_board_info_lbl", None)

        # ---- pick badge text+colour based on dev.status_badge ----
        # v3.12.3: dedicated " BROADCAST " badge when the plate is in
        # DS-cycle and we're only seeing it via passive 0xFFFF mfg adverts.
        # Visually distinct (amber/yellow) so the user can INSTANTLY tell
        # broadcast vs. real connection.
        bcast_history = getattr(self, "_bcast_history", {}).get(mac) or []
        last_bcast_ts = bcast_history[-1][0] if bcast_history else 0
        recent_bcast = bool(last_bcast_ts and (time.time() - last_bcast_ts) < 30)
        # v3.13.13: ghost plates start with "AWAITING" until first real
        # broadcast — so we don't lie with "DISCONNECTED" or claim status.
        if not dev.connected:
            if (getattr(dev, "broadcast_only", False)
                    and not getattr(dev, "_has_first_bcast", False)):
                txt, bg, fg = " AWAITING ", T["card2"], T["sub"]
            elif recent_bcast:
                txt, bg, fg = " [BROADCAST] ", T["amberd"], T["amber"]
            elif dev.status_badge == "ds_alive":
                txt, bg, fg = " DS-ALIVE ", T["amberd"], T["amber"]
            else:
                txt, bg, fg = " DISCONNECTED ", T["redd"], T["red"]
        elif dev._ds_countdown >= 0:
            txt = f" Going to DS in {dev._ds_countdown}s "
            bg, fg = T["amberd"], T["amber"]
        else:
            # v3.16.3: stale-data check — if no notify/broadcast for >60s
            # while we still think we're "connected", switch the badge to
            # an amber STALE state so the user knows data isn't live.
            stale = False
            if dev.last_data:
                try:
                    elapsed = (datetime.now() - dev.last_data).total_seconds()
                    stale = elapsed > 60
                except Exception:
                    stale = False
            if stale:
                txt, bg, fg = " STALE — no data ", T["amberd"], T["amber"]
            elif dev.is_logging:
                # pulsing dot for live indication during recording.
                dot = "●" if getattr(self, "_pulse_phase", True) else "○"
                txt, bg, fg = f" {dot} Connected - Recording ", T["accentd"], T["accent"]
            elif dev.status_badge == "connecting":
                txt, bg, fg = " CONNECTING ", T["amberd"], T["amber"]
            else:
                # green pulsing dot when connected.
                dot = "●" if getattr(self, "_pulse_phase", True) else "○"
                txt, bg, fg = f" {dot} Connected ", T["accentd"], T["accent"]
        if badge_lbl:
            try: badge_lbl.configure(text=txt, bg=bg, fg=fg)
            except Exception: pass

        # Info line: file / interval / power mode.
        if info_lbl:
            try:
                # v3.13.13: ghost plate that hasn't broadcast yet — show a
                # neutral "Awaiting first broadcast" instead of pretending
                # to know recording-status / interval / Deep Sleep.
                if (getattr(dev, "broadcast_only", False)
                        and not getattr(dev, "_has_first_bcast", False)):
                    info_lbl.configure(
                        text=f"{dev.short_addr}\n"
                             f"Awaiting first broadcast...")
                    rec_dot = getattr(dev, "_rec_dot", None)
                    if rec_dot is not None:
                        rec_dot.configure(text="*", fg=T["sub2"])
                    return
                iv_label = next((l for l, v in INTERVAL_OPTIONS if v == dev.remote_interval),
                                f"{dev.remote_interval}s" if dev.remote_interval else "")
                if getattr(dev, "broadcast_only", False):
                    ps = "Deep Sleep"
                elif dev.remote_psave == 2:
                    ps = "Deep Sleep"
                else:
                    ps = "Normal"
                if getattr(dev, "is_logging", False):
                    rec_text = (f"REC every {iv_label}" if iv_label
                                else "REC")
                else:
                    rec_text = "NOT REC"
                fname = (os.path.basename(dev.current_log_path)
                         if dev.current_log_path else "")
                second_line = rec_text + (f"  ->  {fname}" if fname else "")
                # v3.16.5: third line shows Wi-Fi / Email config state and
                # last email send time so the user has a clear at-a-glance
                # readout of remote-notification readiness.
                third_parts = []
                if getattr(dev, "wifi_configured", False):
                    third_parts.append("Wi-Fi ✓")
                else:
                    third_parts.append("Wi-Fi —")
                if getattr(dev, "email_configured", False):
                    third_parts.append("Email ✓")
                else:
                    third_parts.append("Email —")
                last_em = getattr(dev, "last_email_ts", None)
                if last_em:
                    try:
                        delta = int((datetime.now() - last_em).total_seconds())
                        if   delta < 60:    em_age = f"{delta}s"
                        elif delta < 3600:  em_age = f"{delta//60}m"
                        else:               em_age = f"{delta//3600}h"
                        third_parts.append(f"last sent {em_age} ago")
                    except Exception: pass
                third_line = "   ".join(third_parts)
                info_lbl.configure(
                    text=f"{dev.short_addr}   {ps}\n{second_line}\n{third_line}")
                rec_dot = getattr(dev, "_rec_dot", None)
                if rec_dot is not None:
                    if getattr(dev, "is_logging", False):
                        rec_dot.configure(text="*", fg=T["red"])
                    else:
                        rec_dot.configure(text="*", fg=T["sub"])
            except Exception: pass

    # ------------------ TABS / STATUSBAR ------------------
    def _open_connect_popup(self, mac):
        ConnectActionPopup(self, mac)

    def _build_statusbar(self):
        bar = tk.Frame(self.root, bg=T["panel"], height=26)
        bar.pack(fill="x", side="bottom")
        bar.pack_propagate(False)
        def seg(lbl, fn):
            f = mkframe(bar, bg=T["panel"]); f.pack(side="left", padx=10)
            tk.Label(f, text=lbl, bg=T["panel"], fg=T["sub"],
                     font=FONT_XS).pack(side="left")
            fn(f)
        def dl(f):
            self._sb_dl = tk.Label(f, text="-", bg=T["panel"], fg=T["sub2"], font=FONT_XS)
            self._sb_dl.pack(side="left", padx=4)
        def od(f):
            self._sb_od = tk.Label(f, text="-", bg=T["panel"], fg=T["sub2"], font=FONT_XS)
            self._sb_od.pack(side="left", padx=4)
        seg("Download:", dl)
        divider(bar, "v").pack(side="left", fill="y", padx=6)
        seg("Sync:", od)
        divider(bar, "v").pack(side="left", fill="y", padx=6)
        self._sb_conn = tk.Label(bar, text="", bg=T["panel"], fg=T["sub"], font=FONT_XS)
        self._sb_conn.pack(side="right", padx=12)

    def _statusbar_tick(self):
        try:
            n = len(self.devices)
            recording = [d for d in self.devices.values() if d.is_logging]
            rec_txt = f"  {len(recording)} rec" if recording else ""
            self._sb_conn.configure(
                text=f"{n} device{'s' if n != 1 else ''} connected{rec_txt}",
                fg=T["accent"] if recording else T["sub"])
        except Exception: pass
        self.root.after(5000, self._statusbar_tick)

    def _set_dl_status(self, msg, color=None):
        try: self._sb_dl.configure(text=msg, fg=color or T["text"])
        except Exception: pass

    def _set_od_status(self, msg, color=None):
        try: self._sb_od.configure(text=msg, fg=color or T["text"])
        except Exception: pass

    def _rebuild_tab_buttons(self):
        for w in self.tab_bar.winfo_children(): w.destroy()
        labels = [("All Devices", None)] + [
            (self.devices[m].display_label, self.devices[m].color)
            for m in self.tab_macs if m in self.devices]
        for idx, (label, color) in enumerate(labels):
            active = self.active_tab == idx
            b = tk.Label(self.tab_bar, text=label,
                         bg=T["card2"] if active else T["panel"],
                         fg=T["text"] if active else T["sub"],
                         font=FONT_SM, relief="flat", cursor="hand2",
                         padx=12, pady=8)
            b.pack(side="left", padx=(0, 2))
            b.bind("<Button-1>", lambda e, i=idx: self._show_tab(i))

    def _show_tab(self, idx):
        self.active_tab = idx
        self.all_frame.pack_forget()
        for f in self.tab_frames: f.pack_forget()
        if idx == 0:
            self.all_frame.pack(fill="both", expand=True)
        elif idx - 1 < len(self.tab_frames):
            self.tab_frames[idx - 1].pack(fill="both", expand=True)
        self._rebuild_tab_buttons()

    # ------------------ BLE COMMAND QUEUE ------------------
    async def _enqueue_ble(self, dev, cmd):
        try:
            cmd_str = (cmd.decode("utf-8", errors="replace")
                       if isinstance(cmd, (bytes, bytearray)) else str(cmd))
            dbg(f"[BLE>] {getattr(dev,'label','?')} {cmd_str[:120]}")
        except Exception: pass
        if not dev or not dev.client: return
        await dev.ble_cmd_queue.put(cmd)
        if dev._cmd_worker_task is None or dev._cmd_worker_task.done():
            dev._cmd_worker_task = asyncio.create_task(self._ble_cmd_worker(dev))

    async def _ble_cmd_worker(self, dev):
        try:
            while not dev.ble_cmd_queue.empty():
                cmd = await dev.ble_cmd_queue.get()
                if not dev.client or not dev.connected:
                    break
                ok = False
                for attempt in range(3):
                    try:
                        await dev.client.write_gatt_char(WEB_CHAR_UUID, cmd)
                        ok = True
                        break
                    except Exception as e:
                        es = str(e).lower()
                        if "26" in es or "busy" in es or "in progress" in es:
                            await asyncio.sleep(0.4 * (attempt + 1))
                            continue
                        self.root.after(0, lambda er=e:
                            self.log(f"[{dev.label}] BLE write error: {er}", "err"))
                        break
                if not ok:
                    self.root.after(0, lambda c=cmd:
                        self.log(f"[{dev.label}] dropped cmd: {c}", "warn"))
                await asyncio.sleep(0.25)
        except asyncio.CancelledError:
            pass

    # ------------------ SCAN ------------------
    def start_scan(self):
        if self.scan_active: return
        self.scan_active = True
        self._device_cache = {}
        self.scan_btn.configure(text="Scanning...", bg=T["amberd"], fg=T["amber"])
        self.stop_btn.configure(bg=T["redd"], fg=T["red"])
        self.log("[SCAN] Started")
        asyncio.run_coroutine_threadsafe(self._scan_loop(), self.loop)

    def stop_scan(self):
        self.scan_active = False
        self.scan_btn.configure(text="Scan", bg=T["accentd"], fg=T["accent"])
        self.stop_btn.configure(bg=T["card2"], fg=T["sub"])
        self.log("[SCAN] Stopped")

    async def _scan_loop(self):
        EXPIRE = 15
        def cb(device, adv):
            name = device.name or adv.local_name or ""
            self._device_cache[device.address] = {
                "device": device, "name": name,
                "rssi": adv.rssi, "last_seen": datetime.now()}

            # v3.12.0: passive parse of the 0xFFFF manufacturer payload.
            # Firmware v3.0.0 sends this BOTH during the 1-min Normal-mode
            # window after RESET AND during each DS-cycle wake.  We only use
            # it to keep the SLEEPING-card status info up to date — the
            # auto-connect path below runs unconditionally, regardless of
            # whether 0xFFFF is present (no more "broadcast suppresses
            # auto-connect" heuristic).
            #
            # Bleak surfaces a 10-byte adv as
            #   manufacturer_data = {0xFFFF: <8 bytes>}
            # because it strips the 2-byte company ID prefix.  The 8 bytes
            # we get are:
            #   bytes 0..1 = temp*100 (int16 LE)
            #   bytes 2..3 = hum*100  (uint16 LE)
            #   bytes 4..5 = soil*100 (uint16 LE)
            #   byte  6    = flags  (bit0=isLogging, bit1=inDsCycle,
            #                        bit2=hasWifi,   bit3=hasEmail)
            #   byte  7    = interval_min (capped at 255)
            try:
                mfg = getattr(adv, "manufacturer_data", None) or {}
                if 0xFFFF in mfg and name in TARGET_NAMES:
                    payload = bytes(mfg[0xFFFF])
                    if len(payload) >= 8:
                        try:
                            t_raw = struct.unpack("<h", payload[0:2])[0]
                            h_raw = struct.unpack("<H", payload[2:4])[0]
                            s_raw = struct.unpack("<H", payload[4:6])[0]
                            flags = payload[6]
                            iv_min = payload[7]
                            t   = t_raw / 100.0
                            h_v = h_raw / 100.0
                            s_v = s_raw / 100.0
                        except Exception as _e_parse:
                            dbg(f"[ADV-PARSE] {name} parse error: {_e_parse}")
                        else:
                            # Update the SLEEPING-card record (if any).  We
                            # never connect-block based on this payload —
                            # the regular auto-connect logic runs below.
                            in_ds_cycle = bool(flags & 0x02)
                            # v3.12.3: capture broadcast events for graph
                            # visualization (memory only, NEVER saved to
                            # disk).  Only buffer points when the plate is
                            # actually in DS-cycle AND has a measurement
                            # interval set (iv_min > 0).
                            if in_ds_cycle and iv_min > 0:
                                try:
                                    bh = self._bcast_history.setdefault(
                                        device.address, [])
                                    bh.append((time.time(), t, h_v, s_v))
                                    # Cap memory at last 500 points/plate.
                                    if len(bh) > 500:
                                        del bh[:len(bh) - 500]
                                    self._bcast_history[device.address] = bh
                                except Exception: pass
                                # v3.13.11: REMOVED the unconditional
                                # data_queue.append from this code path.
                                # It used to push every broadcast packet
                                # straight into the connected dev's queue
                                # (added in v3.12.3 to mirror broadcast
                                # samples for connected plates), but it
                                # ran for GHOST plates too — bypassing
                                # the time-throttle in _push_bcast and
                                # filling the graph with 20+ duplicate
                                # points per 4-sec burst. The graph is
                                # now fed exclusively through _push_bcast
                                # which enforces the 10-sec throttle.
                                # Mark broadcast event in DEBUG log.
                                try:
                                    short5 = device.address.replace(":", "")\
                                        .replace("-", "").upper()[-5:]
                                except Exception:
                                    short5 = "?????"
                                try:
                                    dbg(f"[BROADCAST] {name} addr={short5} "
                                        f"T={t:.1f} H={h_v:.1f} S={s_v:.1f} "
                                        f"inDS={1 if in_ds_cycle else 0} "
                                        f"ivMin={iv_min}")
                                except Exception: pass
                                # Visible toast / status log line so the
                                # user instantly sees a broadcast event.
                                try:
                                    self.root.after(0, lambda nm=name,
                                                    s5=short5, T_=t, H_=h_v,
                                                    S_=s_v, iv=iv_min:
                                                    self.log(
                                        f"[BROADCAST] {nm} ({s5}) "
                                        f"T={T_:.1f} H={H_:.1f} S={S_:.1f} "
                                        f"interval={iv}m", "warn"))
                                except Exception: pass
                            # v3.13.2: process broadcast also for ghost
                            # devices already in self.devices. Previously
                            # we skipped if device.address was in
                            # self.devices, but ghost (broadcast_only=True)
                            # plates are added there too — and on every
                            # subsequent broadcast we'd skip the update so
                            # _last_bcast_ts froze on the first packet,
                            # making the "Ns ago" counter stuck.
                            _existing = self.devices.get(device.address)
                            # v3.16.35 FIX: an existing device that is NOT
                            # currently GATT-connected must fall through to
                            # the broadcast-processing path so the main
                            # screen ZoneGauge / status indicator can react
                            # to 0xFFFF mfg-data adverts. Previously _is_active
                            # was True for any non-broadcast_only entry, even
                            # after the user pressed Disconnect — that froze
                            # the UI on "AWAITING FIRST BROADCAST" while the
                            # board card sidebar still updated correctly.
                            _is_active = (_existing is not None
                                          and not getattr(
                                              _existing, "broadcast_only",
                                              False)
                                          and getattr(
                                              _existing, "connected",
                                              False))
                            if not _is_active:
                                ds_local = self.settings.get(
                                    "deep_sleep_assignments", {})
                                # v3.13.0: robust lookup. Bleak on macOS uses
                                # CoreBluetooth UUIDs, not MAC addresses, and
                                # those UUIDs sometimes change between Python
                                # runs. Fall back to matching by name+short
                                # address (last 5 hex chars) and migrate the
                                # entry to the current address key if needed.
                                _key = None
                                if device.address in ds_local:
                                    _key = device.address
                                else:
                                    # Compute a normalized "last 5 hex" once
                                    # so we match what was stored on
                                    # _send_setup_sequence (dev.short_addr).
                                    try:
                                        _short5 = (device.address
                                                   .replace(":", "")
                                                   .replace("-", "")
                                                   .upper()[-5:])
                                    except Exception:
                                        _short5 = ""
                                    for _k, _v in list(ds_local.items()):
                                        if (_v.get("label") == name and
                                            _v.get("short_addr", "").upper()
                                                == _short5):
                                            _key = _k
                                            break
                                    if _key is not None and _key != device.address:
                                        # Migrate to current Bleak address.
                                        ds_local[device.address] = ds_local.pop(_key)
                                        _key = device.address
                                        try:
                                            save_settings(self.settings)
                                        except Exception:
                                            pass
                                        try:
                                            dbg(f"[ADV] {name} migrated DS "
                                                f"key {_k} -> {device.address}")
                                        except Exception: pass
                                # v3.13.0: auto-discover. If a TARGET plate is
                                # broadcasting with inDsCycle=1 but we have no
                                # record for it (settings cleared, fresh PC,
                                # etc.) — auto-create a minimal entry so the
                                # UI shows it as DS-active.
                                if _key is None and in_ds_cycle:
                                    try:
                                        _short5 = (device.address
                                                   .replace(":", "")
                                                   .replace("-", "")
                                                   .upper()[-5:])
                                    except Exception:
                                        _short5 = "?????"
                                    ds_local[device.address] = {
                                        "started_at": "(auto-discovered)",
                                        "interval": int(iv_min) * 60 if iv_min else "?",
                                        "filename": "(unknown — recovered from broadcast)",
                                        "label": name,
                                        "short_addr": _short5,
                                    }
                                    _key = device.address
                                    try:
                                        save_settings(self.settings)
                                    except Exception: pass
                                    try:
                                        dbg(f"[ADV] {name} auto-discovered "
                                            f"DS plate at {device.address}")
                                    except Exception: pass

                                if _key is not None:
                                    rec = ds_local[_key]
                                    rec["last_temp"]         = t
                                    rec["last_hum"]          = h_v
                                    rec["last_soil"]         = s_v
                                    rec["last_flags"]        = int(flags)
                                    rec["last_interval_min"] = int(iv_min)
                                    rec["last_seen_ts"]      = time.time()
                                    self.settings["deep_sleep_assignments"] = ds_local
                                    # v3.13.0: feed the broadcast value into
                                    # the main tab graph — create a "ghost"
                                    # DeviceState for the DS plate if this
                                    # is the first broadcast we see, then
                                    # push the data point and redraw.
                                    def _push_bcast(m=_key, n=name,
                                                    tt=t, hh=h_v, ss=s_v,
                                                    fl=int(flags),
                                                    iv=int(iv_min)):
                                        try:
                                            dev = self._ensure_broadcast_device(m, n)
                                            ts_str = datetime.now().strftime(
                                                "%H:%M:%S")
                                            # v3.13.9: stronger throttle.
                                            # Track the throttle on a
                                            # SHARED dict (self._bcast_throttle)
                                            # keyed by mac, so it survives
                                            # any accidental ghost
                                            # recreation. Also raised the
                                            # window to 10 sec to make
                                            # sure ALL packets of a 4-sec
                                            # burst are suppressed plus
                                            # any timing slop.
                                            BCAST_THROTTLE_S = 10.0
                                            now_t = time.time()
                                            if not hasattr(self,
                                                           "_bcast_throttle"):
                                                self._bcast_throttle = {}
                                            last_pt_ts = self._bcast_throttle.get(
                                                m, 0)
                                            should_append = (
                                                (now_t - last_pt_ts)
                                                >= BCAST_THROTTLE_S)
                                            try:
                                                dbg(f"[BCAST-THROTTLE] {m} "
                                                    f"now={now_t:.2f} "
                                                    f"last={last_pt_ts:.2f} "
                                                    f"diff={now_t-last_pt_ts:.2f}s "
                                                    f"append={should_append}")
                                            except Exception: pass
                                            if should_append:
                                                dev.data_queue.append(
                                                    (ts_str, tt, hh, ss))
                                                self._bcast_throttle[m] = now_t
                                                dev._last_pt_ts = now_t
                                                # v3.13.14: persist to CSV
                                                # so the graph and history
                                                # survive program
                                                # restarts and accumulate
                                                # the full DS-mode log.
                                                try:
                                                    self._append_broadcast_csv(
                                                        dev, ts_str,
                                                        tt, hh, ss)
                                                except Exception: pass
                                            # Always update _last_bcast_ts
                                            # (drives the "Ns ago" counter
                                            # — should reset on every
                                            # received broadcast even if
                                            # we don't graph it).
                                            dev._last_bcast_ts = now_t
                                            # v3.13.13: mark that we've
                                            # actually heard from this
                                            # plate in the current
                                            # session. UI uses this flag
                                            # to switch from "Awaiting
                                            # first broadcast" to live
                                            # values.
                                            dev._has_first_bcast = True
                                            # v3.13.5: capture isLogging
                                            # (bit0) and interval (minutes)
                                            # from the 0xFFFF payload so
                                            # the UI can show whether the
                                            # plate is actively recording.
                                            dev.is_logging = bool(fl & 0x01)
                                            if iv and iv < 255:
                                                dev.remote_interval = iv * 60
                                            dev.ds_alive_flags = fl
                                            # Update labels (T/H/S in tab,
                                            # in board card, in all-tab).
                                            # v3.16.25: wrap in try/except —
                                            # _update_values now goes through
                                            # AnimatedNumber / ZoneGauge
                                            # canvases which can throw, and
                                            # an uncaught raise here used to
                                            # ABORT the entire broadcast
                                            # dispatch chain → no graph, no
                                            # board card refresh.
                                            try:
                                                self._update_values(m, tt, hh, ss)
                                            except Exception as _e:
                                                try: dbg(f"[BCAST-UPDATE] _update_values err: {_e}")
                                                except Exception: pass
                                            # Redraw the big graph + mini.
                                            try: self._redraw_big(m)
                                            except Exception: pass
                                            try: self._redraw_mini(m)
                                            except Exception: pass
                                            # Status indicator + sidebar card.
                                            try: self._refresh_status_indicator(m)
                                            except Exception: pass
                                            # v3.13.3: refresh sidebar card
                                            # so its [BROADCAST] badge fires
                                            # and the small T/H/S labels at
                                            # the bottom flip from "--" to
                                            # the live values.
                                            try: self._refresh_board_card(m)
                                            except Exception: pass
                                            self._update_ds_card_live(m)
                                        except Exception as _e:
                                            try: dbg(f"[BCAST-PUSH] err: {_e}")
                                            except Exception: pass
                                    self.root.after(0, _push_bcast)
                                dbg(f"[ADV] {name} addr={device.address[-5:]} "
                                    f"t={t:.1f} h={h_v:.1f} s={s_v:.1f} "
                                    f"flags=0x{flags:02X} ivMin={iv_min} "
                                    f"inDS={in_ds_cycle}")
                            # If the plate ISN'T in DS-cycle (i.e. it's the
                            # 3-min boot window adv post-RESET), drop any
                            # stale DS record AND tear down any ghost
                            # broadcast device + tab so a real GATT connect
                            # can take over.
                            if (not in_ds_cycle
                                    and device.address in self.settings.get(
                                        "deep_sleep_assignments", {})):
                                ds_local = self.settings.get(
                                    "deep_sleep_assignments", {})
                                ds_local.pop(device.address, None)
                                self.settings["deep_sleep_assignments"] = ds_local
                                save_settings(self.settings)
                                # v3.13.0: kill ghost device + its tab so
                                # the regular auto-connect can build a real
                                # connected DeviceState in its place.
                                def _kill_ghost(m=device.address):
                                    g = self.devices.get(m)
                                    if g is not None and getattr(
                                            g, "broadcast_only", False):
                                        try: del self.devices[m]
                                        except Exception: pass
                                        if m in self.tab_macs:
                                            try:
                                                idx = self.tab_macs.index(m)
                                                self.tab_frames[idx].destroy()
                                                self.tab_frames.pop(idx)
                                                self.tab_macs.pop(idx)
                                            except Exception: pass
                                        try: self._rebuild_all_tab()
                                        except Exception: pass
                                        try: self._rebuild_tab_buttons()
                                        except Exception: pass
                                    self._rebuild_boards()
                                self.root.after(0, _kill_ghost)
            except Exception as _e_adv:
                dbg(f"[ADV-PARSE] outer error: {_e_adv}")

            # v3.12.2: do NOT auto-connect to plates while they're in a
            # DS-cycle wake.  The plate fires only a brief (~1.5 s) advert
            # during DS-cycle and is NOT GATT-open — attempting to connect
            # produces the "Connecting... timeout" loop the user reported.
            #
            # We re-parse the 0xFFFF mfg payload here (cheaply) to decide:
            #   bit1 of flags = inDsCycle
            #     1 -> DS-cycle wake -> status is already updated above,
            #          return immediately (NO connect).
            #     0 -> 1-min boot/Normal-mode window after RESET ->
            #          fall through to the regular auto-connect path.
            try:
                _mfg2 = getattr(adv, "manufacturer_data", None) or {}
                if 0xFFFF in _mfg2 and name in TARGET_NAMES:
                    _payload2 = bytes(_mfg2[0xFFFF])
                    if len(_payload2) >= 8:
                        _flags2 = _payload2[6]
                        if _flags2 & 0x02:
                            dbg(f"[ADV] {name} DS-cycle adv "
                                f"(inDsCycle=1) - status updated, "
                                f"no connect")
                            return
                        else:
                            dbg(f"[ADV] {name} Boot-window adv "
                                f"(inDsCycle=0) - proceeding to "
                                f"auto-connect")
            except Exception as _e_dsguard:
                dbg(f"[ADV] DS-guard parse error: {_e_dsguard}")

            # v3.16.1: removed the hard _ds_macs blocking for auto-connect.
            # Stale entries in deep_sleep_assignments (from old sessions)
            # were preventing reconnect to plates that had since been
            # switched back to Normal/Light Sleep mode. The earlier
            # inDsCycle-guard above (which fires `return` on flags & 0x02)
            # already correctly skips auto-connect for plates that are
            # actually in DS RIGHT NOW based on their live broadcasts.
            _existing_dev = self.devices.get(device.address)
            _is_ghost = (_existing_dev is not None
                         and getattr(_existing_dev, "broadcast_only", False))
            _is_real_connection = (_existing_dev is not None
                                    and _existing_dev.connected)
            _can_auto_connect = (
                _existing_dev is None or _is_ghost
            ) and not _is_real_connection
            if (name in TARGET_NAMES and self.auto_var.get()
                    and _can_auto_connect
                    and device.address not in self._connecting):
                self._connecting.add(device.address)
                async def _serialized_connect(addr=device.address, n=name):
                    if not hasattr(self, "_connect_lock"):
                        self._connect_lock = asyncio.Lock()
                    async with self._connect_lock:
                        await self._connect(addr, n, _preadded=True)
                        await asyncio.sleep(0.5)   # v3.13.0: was 1.5 — snappier
                asyncio.run_coroutine_threadsafe(_serialized_connect(), self.loop)
        try:
            # v3.13.0: pass backend-specific options so we get repeated
            # advertisement callbacks. On macOS, CoreBluetooth coalesces
            # duplicate adverts unless AllowDuplicates is set; Bleak >=0.21
            # does this automatically when detection_callback is supplied,
            # but we ALSO request active scanning on Linux/BlueZ so target
            # plates respond to scan-requests with their full payload.
            try:
                scanner = BleakScanner(
                    detection_callback=cb,
                    cb=dict(use_bdaddr=False),
                    bluez=dict(scanning_mode="active"),
                )
            except TypeError:
                # Older Bleak — fall back to plain constructor.
                scanner = BleakScanner(detection_callback=cb)
            await scanner.start()
            while self.scan_active:
                await asyncio.sleep(1.0)
                now = datetime.now()
                for a in [a for a, i in list(self._device_cache.items())
                          if (now - i["last_seen"]).total_seconds() > EXPIRE]:
                    del self._device_cache[a]
                info = sorted(self._device_cache.values(),
                              key=lambda i: i["rssi"] or -999, reverse=True)
                def refresh(info=info):
                    self.device_listbox.delete(0, tk.END)
                    self._scan_results = []
                    ds_addrs = set(self.settings.get("deep_sleep_assignments", {}).keys())
                    awake_items, sleeping_items = [], []
                    for i in info:
                        n = i["name"] or ""
                        if n not in TARGET_NAMES: continue
                        addr = i["device"].address or ""
                        if addr in ds_addrs:
                            sleeping_items.append(i)
                        else:
                            awake_items.append(i)
                    # v3.10.4: show ONLY awake (Normal mode) boards.
                    # Sleeping boards are hidden — the user must press RESET
                    # physically on the board for it to appear in the scanner.
                    visible = 0
                    for i in awake_items:
                        addr = i["device"].address or ""
                        mac5 = addr.replace(":", "").replace("-", "").upper()[-5:] if addr else "?????"
                        rssi = i["rssi"] or 0
                        label = f"* {i['name']:<14} {mac5}   {rssi:>4} dBm"
                        self._scan_results.append(i["device"])
                        self.device_listbox.insert(tk.END, label)
                        self.device_listbox.itemconfig(visible, fg=T["accent"])
                        visible += 1
                    sl = len(sleeping_items)
                    suf = f"  ({sl} sleeping, hidden)" if sl else ""
                    self.scan_btn.configure(
                        text=f"{visible} found{suf}",
                        bg=T["amberd"], fg=T["amber"])
                self.root.after(0, refresh)
            await scanner.stop()
        except Exception as e:
            self.root.after(0, lambda: self.log(f"[SCAN ERR] {e}", "err"))
            self.root.after(0, self.stop_scan)

    def _on_scan_click(self, event):
        idx = self.device_listbox.nearest(event.y)
        if idx < 0 or idx >= len(self._scan_results): return
        device = self._scan_results[idx]
        name = device.name or "Unknown"
        # Manual click on a sleeping plate -> remove from DS list.
        ds_assignments = self.settings.get("deep_sleep_assignments", {})
        if device.address in ds_assignments:
            ds_assignments.pop(device.address, None)
            self.settings["deep_sleep_assignments"] = ds_assignments
            save_settings(self.settings)
            self.log(f"[{name}] removed from DS via manual click", "ok")
            self.root.after(0, self._rebuild_boards)
        if device.address in self._connecting:
            self.log(f"[INFO] {name} connect already in progress")
            return
        if device.address in self.devices and self.devices[device.address].connected:
            self.log(f"[INFO] {name} already connected")
            return
        self.log(f"[MANUAL] Connecting to {name}...")
        self._connecting.add(device.address)
        async def _seq_manual(addr=device.address, n=name):
            if not hasattr(self, "_connect_lock"):
                self._connect_lock = asyncio.Lock()
            async with self._connect_lock:
                await self._connect(addr, n, _preadded=True)
                await asyncio.sleep(0.5)   # v3.13.0: was 1.5 — snappier
        asyncio.run_coroutine_threadsafe(_seq_manual(), self.loop)

    # ------------------ CONNECT / DISCONNECT ------------------
    async def _connect(self, address, name, _preadded=False):
        if not _preadded:
            if address in self._connecting: return
            if address in self.devices and self.devices[address].connected: return
            self._connecting.add(address)
        elif address in self.devices and self.devices[address].connected:
            self._connecting.discard(address)
            return
        # v3.16.0: SEAMLESS UPGRADE PATH.
        # If address already exists in self.devices as a ghost (broadcast_only),
        # we UPGRADE the same DeviceState in-place: keep its data_queue, its
        # tab, its graph history, and just attach a real BleakClient + flip
        # the broadcast_only flag. This eliminates the destroy/recreate
        # flicker and the white-screen pause when transitioning DS -> Normal.
        existing_ghost = (address in self.devices
                          and getattr(self.devices[address],
                                      "broadcast_only", False))
        if existing_ghost:
            dev = self.devices[address]
            dev.status_badge = "connecting"
            try: dbg(f"[CONN] {name} UPGRADING ghost {address} in-place")
            except Exception: pass
        else:
            color = SLOT_COLORS[self._color_idx % len(SLOT_COLORS)]
            self._color_idx += 1
            if address in self.devices:
                try: del self.devices[address]
                except Exception: pass
            dev = DeviceState(address, name, color)
            saved = self.settings.get("device_labels", {})
            if address in saved:
                dev.label = saved[address].get("label", name)
                dev.room  = saved[address].get("room",  "")
            existing_labels = {d.label for d in self.devices.values()}
            if dev.label in existing_labels:
                dev.label = f"{name}-{dev.short_addr}"
            self.devices[address] = dev
        dev._connect_done = False
        dev.status_badge = "connecting"
        self._connect_attempts = getattr(self, "_connect_attempts", {})
        self._connect_attempts[address] = self._connect_attempts.get(address, 0) + 1
        attempt = self._connect_attempts[address]
        # v3.16.5: track first attempt time so the "elapsed" counter is honest.
        self._connect_first = getattr(self, "_connect_first", {})
        if attempt == 1:
            self._connect_first[address] = time.time()
        try:
            dbg(f"[CONN] {name} connect_attempt={attempt} addr={address}")
        except Exception: pass
        # v3.16.5: silence the "Connecting..." spam — only log the first
        # attempt and a periodic summary every 5th retry with elapsed time.
        if attempt == 1:
            self.root.after(0, lambda: self.log(f"[{name}] Connecting..."))
        elif attempt % 5 == 0:
            elapsed = int(time.time() - self._connect_first.get(address, time.time()))
            self.root.after(0, lambda a=attempt, el=elapsed:
                self.log(f"[{name}] Still trying (attempt {a}, {el}s elapsed)", "warn"))
        self.root.after(0, self._rebuild_boards)
        try:
            dev.client = BleakClient(address, timeout=6.0,    # v3.16.0: was 8.0
                disconnected_callback=lambda c, a=address, n=name:
                    self.root.after(0, lambda: self._on_ble_disconnect(a, n)))
            try:
                await asyncio.wait_for(dev.client.connect(), timeout=6.0)   # v3.16.0
            except asyncio.TimeoutError:
                try: await dev.client.disconnect()
                except Exception: pass
                await asyncio.sleep(0.5)   # v3.16.0: was 1.5
                if address in self.devices: del self.devices[address]
                self._connecting.discard(address)
                # v3.16.5: silence "Connect timeout" spam — only log on
                # first attempt or every 5th attempt (matches Connecting log).
                if attempt == 1:
                    self.root.after(0, lambda: self.log(f"[{name}] Connect timeout", "warn"))
                self.root.after(0, self._rebuild_boards)
                # v3.13.0: don't retry if plate is now in deep_sleep_assignments.
                # That happens when the timeout came right after a successful
                # START_DS_COUNTDOWN — plate intentionally went to DS, retrying
                # spams the log and blocks the scanner on macOS.
                _ds_macs_retry = set(self.settings.get(
                    "deep_sleep_assignments", {}).keys())
                if self.auto_var.get() and address not in _ds_macs_retry:
                    self.root.after(3_000, lambda: asyncio.run_coroutine_threadsafe(
                        self._connect(address, name), self.loop))
                return
            except Exception as e:
                self.root.after(0, lambda er=e: self.log(
                    f"[{name}] Connect ERROR: {er}", "err"))
                if address in self.devices: del self.devices[address]
                self._connecting.discard(address)
                self.root.after(0, self._rebuild_boards)
                return
            if not dev.client.is_connected:
                self.root.after(0, lambda: self.log(f"[{name}] Connection failed", "err"))
                if address in self.devices: del self.devices[address]
                self._connecting.discard(address)
                self.root.after(0, self._rebuild_boards)
                return

            # GATT discovery + notify subscribe (with retries on macOS).
            _notify_ok = False
            for _attempt in range(3):
                try:
                    await asyncio.sleep(0.4 + _attempt * 0.8)   # v3.13.0: was 0.8 + 1.7
                    await dev.client.start_notify(WEB_CHAR_UUID,
                        lambda s, d, a=address: self._on_data(a, d))
                    await dev.client.start_notify(LOG_CHAR_UUID,
                        lambda s, d, a=address: self._on_log_chunk(a, d))
                    _notify_ok = True
                    break
                except Exception:
                    pass
            if not _notify_ok:
                try: await dev.client.disconnect()
                except Exception: pass
                await asyncio.sleep(3.0)
                if address in self.devices: del self.devices[address]
                self._connecting.discard(address)
                self.root.after(0, self._rebuild_boards)
                # v3.13.0: don't retry on plates that just entered DS.
                _ds_macs_retry2 = set(self.settings.get(
                    "deep_sleep_assignments", {}).keys())
                if self.auto_var.get() and address not in _ds_macs_retry2:
                    self.root.after(2000, lambda: asyncio.run_coroutine_threadsafe(
                        self._connect(address, name), self.loop))
                return
            dev.connected = True
            # v3.16.5: reset connect-attempt counter on successful connect so
            # next disconnect series starts fresh (not from old high count).
            try:
                self._connect_attempts.pop(address, None)
                self._connect_first.pop(address, None)
            except Exception: pass
            dev.status_badge = "connected"
            # v3.16.0: clear broadcast_only flag now that we have a real
            # GATT connection. The same DeviceState — same data_queue, same
            # tab, same graph history — is now upgraded to live mode.
            dev.broadcast_only = False
            # v3.16.1: plate is clearly NOT in Deep Sleep (we just opened
            # a GATT link to it). Remove any stale entry from
            # deep_sleep_assignments so the scanner stops hiding it as
            # "sleeping" and the auto-connect path doesn't get confused
            # next time.
            try:
                ds = self.settings.get("deep_sleep_assignments", {})
                if address in ds:
                    ds.pop(address, None)
                    self.settings["deep_sleep_assignments"] = ds
                    save_settings(self.settings)
                    dbg(f"[DS-CLEAN] {name} removed from deep_sleep_assignments "
                        f"on successful connect")
            except Exception: pass
            self._connect_time[address] = time.time()
            self.root.after(0, lambda: self._on_device_connected(address))
            # Instant status indicator update — no waiting for next tick.
            self.root.after(
                0, lambda m=address: self._refresh_status_indicator(m))
            self.root.after(
                0, lambda m=address: self._refresh_board_card(m))
            self.root.after(0, lambda: self.log(f"[{name}] Connected", "ok"))
            self.root.after(0, lambda: self.toast.show(f"{dev.label} connected", "ok"))

            await asyncio.sleep(0.5)
            # 1. TIME sync.
            utc_off = int(datetime.now(timezone.utc).astimezone().utcoffset().total_seconds())
            local_epoch = int(time.time()) + utc_off
            await self._enqueue_ble(dev, f"TIME:{local_epoch}".encode())
            # 2. GET_STATUS until time_synced.
            for _ in range(15):
                await asyncio.sleep(0.8)
                await self._enqueue_ble(dev, b"GET_STATUS")
                await asyncio.sleep(0.5)
                if dev.time_synced: break
            # 3. INTERVAL only if plate isn't recording (otherwise leave as-is).
            if not dev.is_logging:
                interval = self.settings.get("device_intervals", {}).get(
                    address, self.settings.get("record_interval", 10))
                await self._enqueue_ble(dev, f"INTERVAL:{interval}".encode())
                dev.remote_interval = interval
            # 4. Plate-side resume: if plate was already logging, just refresh
            #    STATUS so we know its current file (handled in _handle_status).
            # EMAIL_AWAKE: sync firmware flag with current wizard setting
            # so DS-wake routing is correct after a plate RESET.
            try:
                _en = bool(self.settings.get("email_alerts_enabled", False))
                await self._enqueue_ble(dev,
                    (b"EMAIL_EN:1" if _en else b"EMAIL_EN:0"))
            except Exception: pass
            # 5. v3.10.2: push email/wifi/alert config if user has it enabled.
            if self.settings.get("email_alerts_enabled"):
                try:
                    n = await self._push_email_config_to_dev(dev)
                    if n > 0:
                        self.root.after(0, lambda nn=n, lbl=dev.label: self.log(
                            f"[{lbl}] Email config pushed ({nn} commands)", "ok"))
                except Exception as _e:
                    self.root.after(0, lambda _er=_e, lbl=dev.label: self.log(
                        f"[{lbl}] Email push error: {_er}", "err"))
        except Exception as e:
            self.root.after(0, lambda er=e: self.log(f"[{name}] ERROR: {er}", "err"))
            if address in self.devices: del self.devices[address]
        finally:
            try: dev._connect_done = True
            except Exception: pass
            self._connecting.discard(address)

    def _on_device_connected(self, mac):
        dev = self.devices.get(mac)
        if dev:
            self._native_notify("ESP32 Monitor", f"Connected to {dev.display_label}")
        self._add_device_tab(mac)
        if mac in self.tab_macs:
            self._show_tab(self.tab_macs.index(mac) + 1)
        self._refresh_board_card(mac)
        # v3.11.1: auto-open ConnectActionPopup. If the board is logging (log:True),
        # show [Stop] [Edit] [Disconnect]. If not — [Start] [ESP32 Data] [Disconnect].
        # The user doesn't have to click the card manually.
        # Wait 1.5 s for the first STATUS — then show the correct state.
        self.root.after(1500, lambda m=mac: ConnectActionPopup(self, m)
                        if m in self.devices and self.devices[m].connected else None)

    def _on_ble_disconnect(self, mac, name):
        dev = self.devices.get(mac)
        if not dev: return
        if not getattr(dev, "_connect_done", False): return
        if not dev.connected: return
        dev.connected = False
        dev.status_badge = "disconnected"
        self.log(f"[{name}] BLE disconnected", "warn")
        if dev.csv_file:
            try: dev.csv_file.close()
            except Exception: pass
            dev.csv_file = dev.csv_writer = None
        # If the disconnect happened right after DS_COUNTDOWN:0, persist DS.
        ds_assignments = self.settings.get("deep_sleep_assignments", {})
        if dev._ds_countdown == 0 or getattr(dev, "_intentional_disconnect", False):
            ds_assignments[mac] = ds_assignments.get(mac, {
                "started_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                "interval": dev.remote_interval,
                "filename": (os.path.basename(dev.current_log_path)
                             if dev.current_log_path else ""),
                "label": dev.label,
                "short_addr": dev.short_addr,
            })
            self.settings["deep_sleep_assignments"] = ds_assignments
            save_settings(self.settings)
            self.log(f"[{name}] Now in Deep Sleep - auto-reconnect skipped", "warn")
            # v3.16.0: SEAMLESS DOWNGRADE.
            # Don't destroy the tab + DeviceState. Instead, downgrade the
            # SAME dev to broadcast-only mode in-place. Tab stays, graph
            # history (data_queue) preserved, status indicator flips from
            # green LIVE to amber BROADCAST without flicker.
            try:
                dev.broadcast_only = True
                dev.client = None
                dev.connected = False
                dev.status_badge = "broadcast"
                # Clear sticky popup if any so user re-clicks see fresh state.
                self.root.after(0, lambda m=mac:
                                self._refresh_status_indicator(m))
                self.root.after(0, lambda m=mac:
                                self._refresh_board_card(m))
            except Exception: pass
            return
        # Otherwise auto-reconnect.
        if self.auto_var.get():
            self.root.after(3000, lambda: self._auto_reconnect(mac, name))
        self.root.after(0, lambda: self._refresh_board_card(mac))

    def _auto_reconnect(self, mac, name):
        if mac in self.devices and not self.devices[mac].connected:
            self.log(f"[{name}] Auto-reconnecting...")
            del self.devices[mac]
            if mac in self.tab_macs:
                idx = self.tab_macs.index(mac)
                try: self.tab_frames[idx].destroy()
                except Exception: pass
                self.tab_frames.pop(idx); self.tab_macs.pop(idx)
            self._rebuild_all_tab(); self._rebuild_tab_buttons()
            self._rebuild_boards()
            asyncio.run_coroutine_threadsafe(self._connect(mac, name), self.loop)

    def rename_device(self, mac):
        """v3.16.9: restored from earlier versions — opens a small dialog
        where the user can change the device's display label and optionally
        send a SETNAME:<name> + REBOOT to update the BLE-advertised name on
        the plate itself."""
        dev = self.devices.get(mac)
        if not dev: return
        pop = tk.Toplevel(self.root)
        pop.title("Rename Device")
        pop.configure(bg=T["panel"])
        pop.resizable(False, False)
        pop.grab_set()
        center_popup(pop, 400, 280, self.root)
        tk.Label(pop, text="Rename Device", bg=T["card2"], fg=T["text"],
                 font=(FONT_FAMILY, 11, "bold"), pady=10).pack(fill="x")
        body = mkframe(pop, bg=T["panel"])
        body.pack(fill="both", expand=True, padx=16, pady=10)
        tk.Label(body, text="Display name (in app):",
                 bg=T["panel"], fg=T["sub2"], font=FONT_XS).pack(anchor="w")
        ne = tk.Entry(body, font=FONT_SM, bg=T["card2"], fg=T["text"],
                      insertbackground=T["text"], relief="flat",
                      highlightthickness=1, highlightbackground=T["border"],
                      highlightcolor=T["accent"], bd=0)
        ne.insert(0, dev.label or dev.name or "")
        ne.pack(fill="x", pady=(2, 10))
        tk.Label(body, text="ESP32 BLE name (advertised over Bluetooth):",
                 bg=T["panel"], fg=T["sub2"], font=FONT_XS).pack(anchor="w")
        be = tk.Entry(body, font=FONT_SM, bg=T["card2"], fg=T["text"],
                      insertbackground=T["text"], relief="flat",
                      highlightthickness=1, highlightbackground=T["border"],
                      highlightcolor=T["accent"], bd=0)
        be.insert(0, dev.name or "")
        be.pack(fill="x", pady=(2, 4))
        tk.Label(body,
                 text="(Changing BLE name sends SETNAME + REBOOT to plate.)",
                 bg=T["panel"], fg=T["sub"], font=FONT_XS).pack(anchor="w")
        def apply():
            new_label = ne.get().strip()
            new_ble = be.get().strip()
            if new_label:
                dev.label = new_label
                self.settings.setdefault("device_labels", {})[mac] = {
                    "label": dev.label}
                save_settings(self.settings)
                # refresh UI labels
                for attr in ("_name_lbl", "_board_name_lbl"):
                    lbl = getattr(dev, attr, None)
                    if lbl:
                        try: lbl.configure(text=dev.label)
                        except Exception: pass
                try: self._rebuild_boards()
                except Exception: pass
            if new_ble and new_ble != dev.name and dev.client and dev.connected:
                if messagebox.askyesno("Reboot ESP32?",
                    f"Send SETNAME:{new_ble} + REBOOT to plate?\n"
                    "Plate will restart and reconnect with the new name."):
                    asyncio.run_coroutine_threadsafe(
                        self._enqueue_ble(dev, f"SETNAME:{new_ble}".encode()),
                        self.loop)
                    asyncio.run_coroutine_threadsafe(
                        self._enqueue_ble(dev, b"REBOOT"), self.loop)
                    dev.name = new_ble
            pop.destroy()
        br = mkframe(pop, bg=T["panel"])
        br.pack(fill="x", padx=16, pady=(0, 12))
        mkbtn(br, "Save", apply, style="success").pack(side="right")
        mkbtn(br, "Cancel", pop.destroy, style="ghost").pack(side="right", padx=(0, 6))

    def disconnect_device(self, mac):
        asyncio.run_coroutine_threadsafe(self._disconnect(mac), self.loop)

    async def _disconnect(self, mac):
        dev = self.devices.get(mac)
        if not dev: return
        # Spec point 10: Disconnect button does NOT send LOG:STOP - the plate
        # keeps recording.  We just close the BLE link.
        if dev.csv_file:
            try: dev.csv_file.close()
            except Exception: pass
        try:
            if dev.client and dev.client.is_connected:
                await dev.client.disconnect()
        except Exception: pass
        name = dev.label
        self.root.after(0, lambda: self._on_device_disconnected(mac, name))

    def _on_device_disconnected(self, mac, name):
        if mac in self.devices: del self.devices[mac]
        if mac in self.tab_macs:
            idx = self.tab_macs.index(mac)
            self.tab_frames[idx].destroy()
            self.tab_frames.pop(idx); self.tab_macs.pop(idx)
            for d in (self.graph_tab, self.zoom_level, self.pan_offset):
                d.pop(mac, None)
        self._rebuild_all_tab(); self._show_tab(0)
        self._rebuild_boards()
        self._update_rec_status()
        self.log(f"[{name}] Disconnected")
        self.toast.show(f"{name} disconnected", "warn")

    # ------------------ DATA / NOTIFY ------------------
    # ───────── v3.10.2: hardware-side email helpers ─────────
    def _set_status_badge(self, dev, new_badge):
        """Update dev.status_badge with [STATE] dbg log on every change."""
        old = getattr(dev, "status_badge", None)
        if old != new_badge:
            try: dbg(f"[STATE] {dev.label} {old}->{new_badge}")
            except Exception: pass
            dev.status_badge = new_badge

    async def _push_email_config_to_dev(self, dev, override=None):
        """Push WIFI/EMAIL/ALERT config to ONE connected plate. Returns N commands sent.

        v3.16.31: when override dict is provided (used by per-device popup in
        Individual Wi-Fi mode), prefer those values over global settings.  This
        lets each board have its own SSID/SMTP profile.  In Individual mode
        with no override (e.g. from auto-resume) the per-device config from
        settings["device_email_configs"][mac] is used.
        """
        s = self.settings
        # v3.16.31: gather per-device override (if any) for Individual mode
        per_mac_cfg = None
        if s.get("wifi_mode", "unified") == "individual":
            per_mac_cfg = s.get("device_email_configs", {}).get(dev.address, {})
        # Skip if unified mode and email alerts disabled, OR individual mode
        # with no per-device profile yet.
        if s.get("wifi_mode", "unified") == "unified" and not s.get("email_alerts_enabled"):
            dbg(f"[EMAIL-PUSH] {dev.label} skipped — email_alerts_enabled=False (unified)")
            return 0
        # Pick source dict: explicit override > per-mac config > global settings
        src = override or per_mac_cfg or s
        ssid       = (src.get("wifi_ssid")  or "").strip()
        wpass      = (src.get("wifi_pass")  or "")
        sender     = (src.get("email_from") or src.get("smtp_user") or "").strip()
        recipient  = (src.get("email_to")   or sender).strip()
        smtp_user  = (src.get("smtp_user")  or sender).strip()
        smtp_pass  = (src.get("smtp_pass")  or "")
        smtp_host  = (src.get("smtp_host")  or "").strip()
        smtp_port  = int(src.get("smtp_port", 465) or 465)
        # Auto-detect smtp_host from sender if not stored
        if not smtp_host and sender:
            h, p = auto_smtp_for(sender)
            if h: smtp_host, smtp_port = h, p
        n = 0
        if ssid:
            await self._enqueue_ble(dev, f"WIFI:{ssid}:{wpass}".encode())
            n += 1
        if recipient and smtp_host and smtp_user and smtp_pass:
            cmd = (f"EMAIL:{recipient}:{sender}:"
                   f"{smtp_host}:{smtp_port}:{smtp_user}:{smtp_pass}")
            await self._enqueue_ble(dev, cmd.encode())
            n += 1
        # Push thresholds — only ones with checkbox enabled.
        for k_low, k_high, prefix in [
            ("alert_temp_low", "alert_temp_high", "T"),
            ("alert_hum_low",  "alert_hum_high",  "H"),
            ("alert_soil_low", "alert_soil_high", "S")]:
            if s.get(f"{k_low}_enabled"):
                await self._enqueue_ble(dev,
                    f"ALERT:{prefix}_LOW:{s.get(k_low, 0)}".encode()); n += 1
            if s.get(f"{k_high}_enabled"):
                await self._enqueue_ble(dev,
                    f"ALERT:{prefix}_HIGH:{s.get(k_high, 100)}".encode()); n += 1
        try:
            dbg(f"[EMAIL-PUSH] {dev.label} sent {n} commands (wifi+smtp+thresholds)")
        except Exception: pass
        return n


    def _on_data(self, mac, data):
        dev = self.devices.get(mac)
        if not dev: return
        try:
            try:
                if len(data) > 6:
                    dbg(f"[BLE<] {dev.label} text={bytes(data)[:120]!r}")
                else:
                    dbg(f"[BLE<] {dev.label} bin={bytes(data).hex()}")
            except Exception: pass
            dev.last_data = datetime.now()
            if len(data) > 6:
                try:
                    text = data.decode("utf-8", errors="ignore").strip()
                    # ---- STATUS ----
                    if text.startswith("STATUS:"):
                        self._handle_status(mac, text[7:]); return
                    # ---- DS_COUNTDOWN:N ----  (spec point 5)
                    if text.startswith("DS_COUNTDOWN:"):
                        try:
                            n = int(text.split(":", 1)[1])
                        except Exception:
                            n = -1
                        dev._ds_countdown = n
                        dev.status_badge = "ds_countdown"
                        self.root.after(0, lambda lbl=dev.label, k=n: self.log(
                            f"[{lbl}] Going to Deep Sleep in {k}s..."))
                        self.root.after(0, lambda m=mac: self._refresh_board_card(m))
                        if n == 0:
                            # v3.10.1: at countdown=0 IMMEDIATELY force a BLE
                            # disconnect from our side — do not wait for the board
                            # to drop the link itself (it might not manage in time).
                            dev._intentional_disconnect = True
                            self.root.after(0, lambda lbl=dev.label: self.log(
                                f"[{lbl}] DS_COUNTDOWN:0 — disconnecting now", "warn"))
                            async def _force_dc(d=dev):
                                try:
                                    await asyncio.sleep(0.5)
                                    if d.client and d.client.is_connected:
                                        await d.client.disconnect()
                                except Exception: pass
                            try: asyncio.run_coroutine_threadsafe(_force_dc(), self.loop)
                            except Exception: pass
                        return
                    # ---- LOG_STARTED ----
                    if text.startswith("LOG_STARTED:"):
                        log_fname = text[len("LOG_STARTED:"):]
                        dev.is_logging = True
                        if not dev.csv_file:
                            dev.current_log_path = log_fname
                        self.root.after(0, lambda t=text: self.log(
                            f"[{dev.label}] {t}", "ok"))
                        self.root.after(0, lambda: self._update_rec_status())
                        self.root.after(0, lambda m=mac: self._refresh_board_card(m))
                        # v3.16.25: also refresh the LIVE strip above the
                        # graph so it flips from "not recording" to
                        # "RECORDING every Xs" right when recording begins.
                        self.root.after(0, lambda m=mac: self._refresh_status_indicator(m))
                        self._native_notify("ESP32 Monitor",
                                            f"{dev.label}: recording started")
                        if not dev.csv_file:
                            pending = getattr(dev, "_pending_custom_name", "") or os.path.basename(log_fname.lstrip("/"))
                            dev._pending_custom_name = ""
                            self.root.after(0, lambda m=mac, cn=pending:
                                self.start_csv(m, custom_name=cn))
                        popup = getattr(self, "_open_popups", {}).get(mac)
                        if popup:
                            self.root.after(0, lambda p=popup: p.refresh_status())
                        return
                    # ---- LOG_STOPPED ----  (spec point 11)
                    if text.startswith("LOG_STOPPED:"):
                        dev.is_logging = False
                        stopped_path = text[len("LOG_STOPPED:"):].strip()
                        if stopped_path: dev._esp_last_log_path = stopped_path
                        # v3.16.10: remember the local CSV path *before* we
                        # clear it so the statistics popup can read it back.
                        finished_local_csv = dev.current_log_path
                        finished_started_at = getattr(
                            dev, "_recording_started_at", None)
                        dev.current_log_path = None
                        # Flush + close the local CSV mirror so the popup sees
                        # every record we wrote.
                        if dev.csv_file:
                            try: dev.csv_file.flush()
                            except Exception: pass
                            try: dev.csv_file.close()
                            except Exception: pass
                            dev.csv_file = dev.csv_writer = None
                        self.root.after(0, lambda t=text: self.log(
                            f"[{dev.label}] {t}", "ok"))
                        self.root.after(0, lambda: self._update_rec_status())
                        self.root.after(0, lambda m=mac: self._refresh_board_card(m))
                        # v3.16.25: refresh LIVE strip so it flips from
                        # "RECORDING every Xs" back to "not recording".
                        self.root.after(0, lambda m=mac: self._refresh_status_indicator(m))
                        # Auto-download log file then trigger sync.
                        self.root.after(500, lambda m=mac: self.request_esp_log(m))
                        if self.settings.get("auto_sync", True):
                            self.root.after(15000, self._auto_sync_after_download)
                        popup = getattr(self, "_open_popups", {}).get(mac)
                        if popup:
                            self.root.after(0, lambda p=popup: p.refresh_status())
                        # v3.16.10: pop a statistics window so the user sees
                        # AVG / MIN / MAX and a record-by-record breakdown.
                        self.root.after(
                            300,
                            lambda m=mac, p=finished_local_csv,
                                   s=finished_started_at:
                                self._open_statistics_view(m, p, s))
                        return
                    # ---- LOG_ERR ----
                    if text.startswith("LOG_ERR:"):
                        err = text[len("LOG_ERR:"):]
                        if dev.csv_file:
                            self.root.after(0, lambda m=mac: self.stop_csv(m))
                        self.root.after(0, lambda t=text: self.log(
                            f"[{dev.label}] {t}", "err"))
                        return
                    if text in ("OK_REBOOT", "ALERT_OK", "CLEAR_OK"):
                        self.root.after(0, lambda t=text: self.log(
                            f"[{dev.label}] -> {t}", "ok"))
                        return
                    # v3.10.2: email / wifi / alert notifications from plate
                    if text == "EMAIL_TEST_OK":
                        self.settings["email_test_status"] = "ok"
                        self.settings["email_last_test"] = datetime.now().strftime("%Y-%m-%d %H:%M")
                        save_settings(self.settings)
                        # v3.16.5: track per-device last email timestamp
                        # so the card can show "Last email: Xm ago".
                        dev.last_email_ts = datetime.now()
                        self.root.after(0, lambda: self.toast.show(
                            "✓ Email test passed", "ok"))
                        self.root.after(0, lambda: self.log(
                            f"[{dev.label}] EMAIL_TEST_OK", "ok"))
                        try:
                            if hasattr(self, "_email_refresh_status"):
                                self.root.after(0, self._email_refresh_status)
                        except Exception: pass
                        return
                    if text == "EMAIL_TEST_FAIL":
                        self.settings["email_test_status"] = "fail"
                        self.settings["email_last_test"] = datetime.now().strftime("%Y-%m-%d %H:%M")
                        save_settings(self.settings)
                        self.root.after(0, lambda: self.toast.show(
                            "✗ Email test failed - check creds/wifi", "err"))
                        self.root.after(0, lambda: self.log(
                            f"[{dev.label}] EMAIL_TEST_FAIL", "err"))
                        try:
                            if hasattr(self, "_email_refresh_status"):
                                self.root.after(0, self._email_refresh_status)
                        except Exception: pass
                        return
                    if text in ("WIFI_OK", "EMAIL_OK", "WIFI_CLEARED",
                                "EMAIL_CLEARED", "ALERTS_CLEARED"):
                        self.root.after(0, lambda t=text: self.log(
                            f"[{dev.label}] -> {t}", "ok"))
                        return
                    # v3.13.10: catch-all for ack-style replies — anything
                    # ending with _OK, _ON, _OFF, or starting with DEL_,
                    # CLEAR_, MODE_, PB_, STAY_, SYSLOG_. These would
                    # previously fall through into the binary parser and
                    # produce the "203°C / 165%" bug.
                    _ack_prefixes = ("MODE_", "PB_ALIVE", "STAY_",
                                     "SYSLOG_", "DEL_", "CLEAR_",
                                     "ALERT_", "OK_")
                    _ack_suffixes = ("_OK", "_ON", "_OFF", "_CLEARED",
                                     "_FAIL")
                    if (any(text.startswith(p) for p in _ack_prefixes) or
                            any(text.endswith(s) for s in _ack_suffixes)):
                        self.root.after(0, lambda t=text: self.log(
                            f"[{dev.label}] -> {t}", "ok"))
                        return
                    # v3.13.10: any other text reply — also do NOT let it
                    # fall through. Log at debug level only.
                    if text and any(c.isalpha() for c in text[:3]):
                        try: dbg(f"[BLE<] {dev.label} unhandled text: {text}")
                        except Exception: pass
                        return
                except Exception: pass

            # v3.13.10: binary sensor packet is EXACTLY 6 bytes.
            # Critical fix: was `len(data) >= 6` — that fell through from
            # the text-handler block when an unknown text reply arrived
            # (e.g. "MODE_NORMAL_OK", "MODE_DS_OK", "STAY_NORMAL_OK",
            # "PB_ALIVE_ON" — all >6 bytes). The first two characters of
            # such replies were then re-parsed as int16, giving values
            # like 203°C / 165% (the "M" + "O" of "MODE..." = 20301
            # = 203.01 after / 100). The fix is to require EXACT length 6.
            if len(data) == 6:
                temp = struct.unpack("<h", data[0:2])[0] * 0.01
                hum  = struct.unpack("<H", data[2:4])[0] * 0.01
                soil = struct.unpack("<H", data[4:6])[0] * 0.01
                ts   = datetime.now().strftime("%H:%M:%S")
                dev.temp = temp; dev.hum = hum; dev.soil = soil
                dev.data_queue.append((ts, temp, hum, soil))
                self.root.after(0, lambda t=temp, h=hum, s=soil, m=mac:
                                self._update_values(m, t, h, s))
                if dev.is_logging and dev.csv_writer:
                    iv = self.settings.get("device_intervals", {}).get(
                        mac, self.settings.get("record_interval", 10))
                    now_t = time.time()
                    if dev.last_csv_write is None or (now_t - dev.last_csv_write) >= iv:
                        dt_str = datetime.now().strftime("%d.%m.%Y %H:%M:%S")
                        try:
                            dev.csv_writer.writerow(
                                [dt_str, f"{temp:.2f}", f"{hum:.2f}",
                                 f"{soil:.2f}", dev.label])
                            dev.csv_file.flush()
                            dev.last_csv_write = now_t
                        except Exception as e:
                            self.root.after(0, lambda er=e:
                                self.log(f"[CSV WRITE ERR] {er}", "err"))
                self.root.after(0, lambda t=temp, h=hum, s=soil, m=mac:
                                self.alert_mgr.check(m, t, h, s))
        except Exception as e:
            self.root.after(0, lambda: self.log(f"[DATA ERR] {e}", "err"))

    def _handle_status(self, mac, payload):
        dev = self.devices.get(mac)
        if not dev: return
        parts = {}
        for kv in payload.split(","):
            if "=" in kv:
                k, v = kv.split("=", 1)
                parts[k.strip()] = v.strip()
        if "interval" in parts:
            try:
                new_iv = int(parts["interval"])
                # v3.16.24: when interval changes on an already-recording
                # plate, refresh the bottom "REC X (Y sec)" status line so
                # it doesn't keep showing the old interval.
                if new_iv != dev.remote_interval:
                    dev.remote_interval = new_iv
                    if dev.is_logging:
                        self.root.after(0, self._update_rec_status)
                else:
                    dev.remote_interval = new_iv
            except Exception: pass
        if "psave" in parts:
            try: dev.remote_psave = int(parts["psave"])
            except Exception: pass
        if "timesynced" in parts:
            dev.time_synced = parts["timesynced"] == "1"
        # v3.16.5: track Wi-Fi / Email configuration state from STATUS payload
        # so the UI can show "Wi-Fi: configured / Email: configured" badges.
        if "wifi" in parts:
            try: dev.wifi_configured = parts["wifi"] == "1"
            except Exception: pass
        if "email" in parts:
            try: dev.email_configured = parts["email"] == "1"
            except Exception: pass
        if "logging" in parts:
            try:
                is_log = int(parts["logging"]) == 1
                if is_log != dev.is_logging:
                    dev.is_logging = is_log
                    # v3.16.24: refresh ALL UI that depends on is_logging,
                    # not just the bottom status bar.  Previously the
                    # status-indicator strip ("LIVE - CONNECTED - not
                    # recording") was stale because we only repainted
                    # the rec-status label.
                    self.root.after(0, lambda: self._update_rec_status())
                    self.root.after(0,
                        lambda m=mac: self._refresh_status_indicator(m))
                    self.root.after(0,
                        lambda m=mac: self._refresh_board_card(m))
            except Exception: pass
        if "file" in parts and parts["file"] != "none":
            remote_file = parts["file"]
            if dev.is_logging and not dev.csv_file:
                # Plate already recording, open local CSV for append.
                try:
                    base = self.settings.get("onedrive_folder", "").strip()
                    log_folder = os.path.join(base, "LOG") if base and os.path.isdir(base) else self.log_dir
                    os.makedirs(log_folder, exist_ok=True)
                    fname = os.path.basename(remote_file.lstrip("/"))
                    if not fname.lower().endswith(".csv"): fname += ".csv"
                    local_path = os.path.join(log_folder, fname)
                    need_header = not os.path.exists(local_path)
                    dev.csv_file = open(local_path, "a", newline="", encoding="utf-8-sig")
                    dev.csv_writer = csv.writer(dev.csv_file, delimiter=";")
                    if need_header:
                        dev.csv_writer.writerow(
                            ["DateTime", "Temp", "Air Humidity", "Soil Humidity", "Device"])
                        dev.csv_file.flush()
                    dev.current_log_path = local_path
                    # v3.16.24: parse start-time from filename "*_YYYYMMDD_HHMMSS.csv"
                    # so the battery indicator works after RESUME (otherwise
                    # _recording_started_at would only be set by start_csv).
                    try:
                        import re
                        m = re.search(r"_(\d{8})_(\d{6})\.csv$", fname)
                        if m:
                            ts = datetime.strptime(
                                m.group(1) + m.group(2), "%Y%m%d%H%M%S")
                            dev._recording_started_at = ts
                        else:
                            dev._recording_started_at = datetime.now()
                    except Exception:
                        dev._recording_started_at = datetime.now()
                    self.log(f"[{dev.label}] Resuming local CSV: {fname}", "ok")
                except Exception as _e:
                    self.log(f"[{dev.label}] CSV reopen failed: {_e}", "err")
                    dev.current_log_path = remote_file
            else:
                dev.current_log_path = parts["file"]
        try:
            dev.spiffs_used  = int(parts.get("used", 0))
            dev.spiffs_total = int(parts.get("total", 0))
        except Exception: pass
        iv = dev.remote_interval or "?"
        iv_label = next((l for l, v in INTERVAL_OPTIONS if v == iv), f"{iv}s")
        ps_txt = "DEEP" if dev.remote_psave == 2 else "OFF"
        # v3.16.6: STATUS messages came every 10s and flooded the program
        # log (~360 lines/hour). They now go ONLY to the debug log file
        # (~/esp32_monitor_debug.log) and ONLY appear in the program log
        # when something actually CHANGES (mode flip, recording start/stop,
        # interval change, time-sync flip).
        status_signature = (iv_label, ps_txt,
                            bool(dev.time_synced), bool(dev.is_logging))
        prev_sig = getattr(dev, "_last_status_sig", None)
        if prev_sig != status_signature:
            dev._last_status_sig = status_signature
            # First STATUS or a real change — log it.
            self.log(f"[{dev.label}] STATUS  iv:{iv_label} psave:{ps_txt} "
                     f"sync:{1 if dev.time_synced else 0} log:{dev.is_logging}")
        else:
            # Same as last STATUS — only debug log, not program log.
            try:
                dbg(f"[STATUS][{dev.label}] iv={iv_label} psave={ps_txt} "
                    f"sync={1 if dev.time_synced else 0} log={dev.is_logging}")
            except Exception: pass
        self.root.after(0, lambda: self._refresh_board_card(mac))
        self.root.after(0, lambda: self._refresh_tab_status_info(mac))
        popup = getattr(self, "_open_popups", {}).get(mac)
        if popup:
            self.root.after(0, lambda p=popup: p.refresh_status() if p else None)

    def _update_values(self, mac, temp, hum, soil):
        dev = self.devices.get(mac)
        if not dev: return
        # v3.16.7: detect threshold breaches per-metric so the displayed
        # value can be flagged with ⚠️ and red color, not just buried in
        # a [ALERT] log line.
        s = self.settings
        def _breached(metric, val):
            if val is None: return False
            try:
                if metric == "temp":
                    if s.get("alert_temp_low_enabled") and val < s.get("alert_temp_low", 16): return True
                    if s.get("alert_temp_high_enabled") and val > s.get("alert_temp_high", 35): return True
                elif metric == "hum":
                    if s.get("alert_hum_low_enabled")  and val < s.get("alert_hum_low", 30):  return True
                    if s.get("alert_hum_high_enabled") and val > s.get("alert_hum_high", 70): return True
                elif metric == "soil":
                    if s.get("alert_soil_low_enabled")  and val < s.get("alert_soil_low", 20):  return True
                    if s.get("alert_soil_high_enabled") and val > s.get("alert_soil_high", 90): return True
            except Exception: pass
            return False
        breach_t = _breached("temp", temp)
        breach_h = _breached("hum",  hum)
        breach_s = _breached("soil", soil)
        # restore proper foreground colors when fresh data arrives
        # (timeout_tick may have set them to T["sub"] grey for stale state).
        color_map = {"_temp_lbl": T["red"], "_hum_lbl": T["blue"], "_soil_lbl": T["accent"],
                     "_all_temp": T["red"], "_all_hum": T["blue"], "_all_soil": T["accent"],
                     "_board_temp": T["red"], "_board_hum": T["blue"], "_board_soil": T["accent"]}
        breach_map = {"_temp_lbl": breach_t, "_hum_lbl": breach_h, "_soil_lbl": breach_s,
                      "_all_temp": breach_t, "_all_hum": breach_h, "_all_soil": breach_s,
                      "_board_temp": breach_t, "_board_hum": breach_h, "_board_soil": breach_s}
        for attr, val in [
            ("_temp_lbl", temp), ("_hum_lbl",  hum),  ("_soil_lbl",  soil),
            ("_all_temp", temp), ("_all_hum",  hum),  ("_all_soil",  soil),
            ("_board_temp", temp), ("_board_hum", hum), ("_board_soil", soil),
        ]:
            lbl = getattr(dev, attr, None)
            if lbl:
                try:
                    is_breach = breach_map.get(attr, False)
                    target_fg = T["red"] if is_breach else color_map.get(attr, T["text"])
                    prefix = "⚠ " if is_breach else ""
                    new_text = f"{prefix}{val:.1f}"
                    # v3.16.12: if it's an AnimatedNumber widget, just
                    # call configure() — its internal slide-up + glow
                    # animation runs automatically.  For plain Labels
                    # (the small T/H/S badges) use the Animator tweener.
                    if isinstance(lbl, AnimatedNumber):
                        lbl.configure(text=new_text, fg=target_fg)
                    else:
                        self.anim.tween_number(lbl, val, suffix="",
                                               fg=None, prefix=prefix,
                                               dur_ms=350)
                        self.anim.crossfade_color(lbl, "fg", target_fg,
                                                  dur_ms=320)
                except Exception: pass
        ll = getattr(dev, "_last_lbl", None)
        if ll:
            try:
                ll.configure(text="data just now")
                # v3.16.11: animate the "freshness" colour briefly to draw
                # the eye — accent green for a beat, then settle.
                self.anim.crossfade_color(ll, "fg", T["accent"], dur_ms=250)
            except Exception: pass
        # v3.16.15: push values + thresholds into the gauge bars.
        # v3.16.25: per-bar try/except so a failure on one bar (e.g.
        # ZoneGauge canvas not mapped yet, threshold None handling) does
        # not silently kill the other two bars.
        for bar_attr, val, lo_key, hi_key in (
            ("_temp_bar", temp, "alert_temp_low",  "alert_temp_high"),
            ("_hum_bar",  hum,  "alert_hum_low",   "alert_hum_high"),
            ("_soil_bar", soil, "alert_soil_low",  "alert_soil_high"),
        ):
            try:
                bar = getattr(dev, bar_attr, None)
                if bar is None: continue
                bar.set_thresholds(self.settings.get(lo_key),
                                   self.settings.get(hi_key))
                bar.set_value(val)
            except Exception as _e:
                try: dbg(f"[GAUGE-UPDATE] {bar_attr} err: {_e}")
                except Exception: pass

    # ------------------ ESP32 LOG TRANSFER ------------------
    def _on_log_chunk(self, mac, data):
        dev = self.devices.get(mac)
        if not dev: return
        try:
            text = data.decode("utf-8", errors="ignore")
        except Exception:
            text = data.decode("latin-1", errors="ignore")
        ts = text.strip()
        # v3.16.28: LIST_FILES response — firmware sends LIST_START,
        # then one "FILE:name|size" or "name|size|mtime" line per file,
        # then LIST_END.  Collect these into dev._esp_file_list so the
        # ESP32 file-browser UI can render them.
        if ts == "LIST_START":
            dev._esp_file_list = []
            dev._esp_listing = True
            return
        if ts == "LIST_END":
            dev._esp_listing = False
            files = list(getattr(dev, "_esp_file_list", []))
            self.root.after(0, lambda m=mac, fl=files:
                            self._on_esp_file_list(m, fl))
            return
        if getattr(dev, "_esp_listing", False):
            # Accept lines like "filename.csv|12345" or "FILE:filename.csv|12345"
            line = ts
            if line.startswith("FILE:"):
                line = line[len("FILE:"):]
            parts = line.split("|")
            if len(parts) >= 1 and parts[0]:
                fname = parts[0].strip().lstrip("/")
                if fname:
                    try: size = int(parts[1]) if len(parts) >= 2 else 0
                    except Exception: size = 0
                    dev._esp_file_list.append((fname, size))
            return
        # v3.16.28: DEL_FILE response.
        if ts.startswith("DEL_OK:"):
            fname = ts[len("DEL_OK:"):].strip().lstrip("/")
            self.root.after(0, lambda m=mac, f=fname:
                            self._on_esp_file_deleted(m, f, True, ""))
            return
        if ts.startswith("DEL_ERR:"):
            err = ts[len("DEL_ERR:"):].strip()
            self.root.after(0, lambda m=mac, e=err:
                            self._on_esp_file_deleted(m, "", False, e))
            return
        if ts.startswith("FILE_START:") or ts == "LOG_START":
            dev.esp_log_buffer = []
            dev.esp_log_downloading = True
            if ts.startswith("FILE_START:"):
                dev.esp_log_buffer.append(ts + "\n")
            self.root.after(0, lambda: self._set_dl_status("Downloading...", T["amber"]))
            self.root.after(0, lambda: self.log(f"[{dev.label}] File transfer started"))
            return
        if ts in ("FILE_END", "LOG_END"):
            dev.esp_log_downloading = False
            expected = getattr(dev, "_expected_dl_fname", None) or ""
            if expected.endswith(".txt"):
                self.root.after(0, lambda: self._save_syslog(mac))
            else:
                self.root.after(0, lambda: self._save_esp_log(mac))
            self.root.after(0, lambda: self._set_dl_status("Download complete", T["accent"]))
            return
        if ts in ("FILE_NOT_FOUND", "FILE_ERR", "NO_LOG", "NO_FILES"):
            dev.esp_log_downloading = False
            self.root.after(0, lambda: self.log(f"[{dev.label}] No log on ESP32", "warn"))
            self.root.after(0, lambda: self._set_dl_status("No log found", T["sub"]))
            return
        if dev.esp_log_downloading:
            # v3.13.0: Detect full lines for both CSV log AND firmware syslog.
            # CSV log format:   "dd.mm.yyyy hh:mm:ss; T; H; ..."   (dots at idx 2,5)
            # Syslog format:    "[dd.mm.yyyy hh:mm:ss][LEVEL] msg" (dots at idx 3,6
            #                    AND starts with '[')
            # Old code only checked CSV positions, so syslog lines all got
            # concatenated to the FILE_START header — and that header line
            # was later filtered out in _save_syslog, leaving an empty file.
            looks_like_full_line = bool(
                len(ts) > 0 and (
                    (len(ts) >= 10 and ts[2] == "." and ts[5] == ".") or
                    (len(ts) >= 21 and ts[0] == "[" and
                                       ts[3] == "." and ts[6] == ".") or
                    ts.startswith("T+") or ts.startswith("DateTime")
                )
            )
            if looks_like_full_line:
                dev.esp_log_buffer.append(ts + "\n")
            else:
                if dev.esp_log_buffer:
                    last = dev.esp_log_buffer[-1].rstrip("\n")
                    dev.esp_log_buffer[-1] = last + ts + "\n"
                else:
                    dev.esp_log_buffer.append(ts + "\n")

    def _save_esp_log(self, mac):
        dev = self.devices.get(mac)
        if not dev or not dev.esp_log_buffer:
            self.log(f"[{dev.label if dev else mac}] Nothing to save", "warn")
            return
        base = self.settings.get("onedrive_folder", "").strip()
        log_folder = os.path.join(base, "LOG") if base and os.path.isdir(base) else self.log_dir
        os.makedirs(log_folder, exist_ok=True)
        content = "".join(dev.esp_log_buffer)
        # Filename priority: FILE_START line -> expected -> current_log_path -> auto.
        orig = None
        for chunk in dev.esp_log_buffer[:3]:
            st = chunk.strip()
            if st.startswith("FILE_START:"):
                raw = st[len("FILE_START:"):].split("|")[0].strip().lstrip("/")
                if raw.endswith(".csv"): orig = raw
                break
        if not orig: orig = getattr(dev, "_expected_dl_fname", None)
        if not orig and dev.current_log_path:
            cand = os.path.basename(str(dev.current_log_path).lstrip("/"))
            if cand.endswith(".csv"): orig = cand
        fname = orig or f"{dev.short_addr}_{datetime.now().strftime('%Y%m%d_%H%M%S')}.csv"
        path = os.path.join(log_folder, fname)
        rows = []
        for raw in content.replace("\r\n", "\n").replace("\r", "\n").split("\n"):
            raw = raw.strip()
            if not raw: continue
            skip = ("DateTime", "FILE_START", "LOG_START", "FILE_END", "LOG_END",
                    "ALL_FILES", "LIST_", "NO_LOG", "NO_FILES", "LOG_ERR")
            if any(raw.startswith(p) for p in skip): continue
            parts = [p.strip().rstrip(";").strip() for p in raw.split(";")]
            parts = [p for p in parts if p]
            if len(parts) >= 4:
                rows.append(parts[:5])
        if not rows:
            self.log(f"[{dev.label}] Downloaded file is empty", "warn")
            dev.esp_log_buffer = []; return
        device_name = dev.label or dev.short_addr
        # Merge with existing CSV (dedupe by DateTime).
        existing_dts = set()
        existing_rows = []
        if os.path.exists(path):
            try:
                with open(path, "r", encoding="utf-8-sig") as fr:
                    reader = csv.reader(fr, delimiter=";")
                    for i, row in enumerate(reader):
                        if i == 0 and row and row[0].lower().startswith("datetime"):
                            continue
                        if not row: continue
                        existing_rows.append(row)
                        if row[0]: existing_dts.add(row[0].strip())
            except Exception: pass
        new_rows_added = 0
        merged = list(existing_rows)
        for r in rows:
            dt = (r[0] if len(r) > 0 else "").strip()
            if not dt or dt in existing_dts: continue
            existing_dts.add(dt)
            temp = r[1] if len(r) > 1 else ""
            airh = r[2] if len(r) > 2 else ""
            soil = r[3] if len(r) > 3 else ""
            merged.append([dt, temp, airh, soil, device_name])
            new_rows_added += 1
        def _key(row):
            try:
                d, t = row[0].split(" ", 1)
                day, mon, year = d.split(".")
                return (year, mon, day, t)
            except Exception:
                return ("0000", "00", "00", "00:00:00")
        try: merged.sort(key=_key)
        except Exception: pass
        try:
            with open(path, "w", newline="", encoding="utf-8-sig") as f:
                w = csv.writer(f, delimiter=";")
                w.writerow(["DateTime", "Temp", "Air Humidity", "Soil Humidity", "Device"])
                for row in merged:
                    while len(row) < 5: row = list(row) + [""]
                    w.writerow(row[:5])
            self._last_dl_time[mac] = time.time()
            if new_rows_added > 0:
                self.log(f"[{dev.label}] Merged -> {fname} (+{new_rows_added} new, {len(merged)} total)", "ok")
                self.toast.show(f"{dev.label}: +{new_rows_added} rows -> {fname}", "ok")
            else:
                self.log(f"[{dev.label}] {fname} already up to date ({len(merged)} rows)", "ok")
            dev.esp_log_buffer = []
        except Exception as e:
            self.log(f"[{dev.label}] Save failed: {e}", "err"); return
        # Spec point 11: update graph from downloaded data.
        self._load_esp_log_to_queue(mac, content)
        if self.settings.get("auto_sync", True):
            self.root.after(2000, self._auto_sync_after_download)

    def _auto_sync_after_download(self):
        folder = self.settings.get("onedrive_folder", "").strip()
        if not folder or not os.path.isdir(folder): return
        if not has_internet(): return
        last = self._last_sync_time or 0
        if time.time() - last < 30: return
        self._do_onedrive_sync(folder, silent=True)

    def _load_esp_log_to_queue(self, mac, content):
        dev = self.devices.get(mac)
        if not dev: return
        loaded = 0
        for line in content.splitlines():
            if not line or line.startswith("DateTime"): continue
            parts = line.split(";")
            if len(parts) >= 4:
                try:
                    dev.data_queue.append((parts[0].strip(),
                                           float(parts[1]), float(parts[2]), float(parts[3])))
                    loaded += 1
                except Exception: pass
        if loaded:
            self.log(f"[{dev.label}] Loaded {loaded} records into graph")

    def request_esp_log(self, mac):
        dev = self.devices.get(mac)
        if not dev or not dev.client or not dev.connected:
            self.log("[ERR] Device not connected", "err"); return
        self.log(f"[{dev.label}] Requesting log from ESP32...")
        dev.esp_log_buffer = []
        dev.esp_log_downloading = True
        dev._expected_dl_fname = None
        target_fname = None
        cand = getattr(dev, "_esp_last_log_path", None)
        if cand:
            base = os.path.basename(str(cand).lstrip("/"))
            if base.endswith(".csv"): target_fname = base
        if not target_fname and dev.current_log_path:
            cand = os.path.basename(str(dev.current_log_path).lstrip("/"))
            if cand.endswith(".csv"): target_fname = cand
        if target_fname:
            dev._expected_dl_fname = target_fname
        self._set_dl_status("Requesting...", T["amber"])
        async def _send():
            try:
                if target_fname:
                    cmd = f"GET_FILE:{target_fname}".encode()
                    await self._enqueue_ble(dev, cmd)
                else:
                    await self._enqueue_ble(dev, b"GET_LOG")
            except Exception as e:
                self.root.after(0, lambda er=e:
                    self.log(f"[{dev.label}] GET_LOG error: {er}", "err"))
                dev.esp_log_downloading = False
        asyncio.run_coroutine_threadsafe(_send(), self.loop)

    def clear_esp_log(self, mac):
        dev = self.devices.get(mac)
        if not dev or not dev.client:
            self.log("[ERR] Device not connected", "err"); return
        if not messagebox.askyesno("Clear ESP32 Log",
            f"Delete ALL log files on {dev.label}?\nCannot be undone."):
            return
        asyncio.run_coroutine_threadsafe(
            self._enqueue_ble(dev, b"CLEAR_LOG"), self.loop)

    # v3.16.28: ESP32 flash browser — list files actually present on the
    # plate (vs. local CSV mirror).  Uses LIST_FILES BLE command; firmware
    # responds with LIST_START / FILE:name|size lines / LIST_END which
    # are parsed in _on_log_chunk and dispatched back here.
    def request_esp_file_list(self, mac):
        dev = self.devices.get(mac)
        if not dev or not dev.client or not dev.connected:
            self.log("[ERR] Device not connected", "err"); return
        dev._esp_file_list = []
        dev._esp_listing = True
        self.log(f"[{dev.label}] Requesting file list from ESP32...")
        asyncio.run_coroutine_threadsafe(
            self._enqueue_ble(dev, b"LIST_FILES"), self.loop)

    def request_esp_file_delete(self, mac, fname):
        """Delete a specific file from ESP32 flash."""
        dev = self.devices.get(mac)
        if not dev or not dev.client or not dev.connected:
            self.log("[ERR] Device not connected", "err"); return
        # Strip any leading slash for consistency with firmware.
        clean = (fname or "").strip().lstrip("/")
        if not clean:
            self.log("[ERR] empty filename", "err"); return
        self.log(f"[{dev.label}] DEL_FILE:{clean}", "warn")
        asyncio.run_coroutine_threadsafe(
            self._enqueue_ble(dev, f"DEL_FILE:{clean}".encode()), self.loop)

    def request_esp_file_download(self, mac, fname):
        """Download a specific file from ESP32 flash to local LOG folder."""
        dev = self.devices.get(mac)
        if not dev or not dev.client or not dev.connected:
            self.log("[ERR] Device not connected", "err"); return
        clean = (fname or "").strip().lstrip("/")
        dev.esp_log_buffer = []
        dev.esp_log_downloading = True
        dev._expected_dl_fname = clean
        self._set_dl_status("Downloading...", T["amber"])
        self.log(f"[{dev.label}] GET_FILE:{clean}")
        asyncio.run_coroutine_threadsafe(
            self._enqueue_ble(dev, f"GET_FILE:{clean}".encode()), self.loop)

    def _on_esp_file_list(self, mac, files):
        """Called from _on_log_chunk after LIST_END.  Forward to any
        open DeviceFileManager popup for that device."""
        dev = self.devices.get(mac)
        if dev is None: return
        self.log(f"[{dev.label}] ESP32 lists {len(files)} file(s)", "ok")
        popup = getattr(self, "_open_file_managers", {}).get(mac)
        if popup is not None:
            try: popup.update_esp_file_list(files)
            except Exception as _e:
                try: self.log(f"[ESP-LIST] popup err: {_e}", "err")
                except Exception: pass

    def _on_esp_file_deleted(self, mac, fname, ok, err):
        dev = self.devices.get(mac)
        if dev is None: return
        if ok:
            self.log(f"[{dev.label}] Deleted from ESP32: {fname}", "ok")
            # Auto-refresh the list so deleted file disappears.
            self.root.after(300, lambda m=mac: self.request_esp_file_list(m))
        else:
            self.log(f"[{dev.label}] Delete failed: {err}", "err")
            try: self.toast.show(f"Delete failed: {err}", "err")
            except Exception: pass

    def request_syslog(self, mac):
        """Download /syslog.txt from the ESP32 and save it locally."""
        dev = self.devices.get(mac)
        if not dev or not dev.client or not dev.connected:
            self.log("[ERR] Device not connected", "err"); return
        self.log(f"[{dev.label}] Requesting syslog from ESP32...")
        dev.esp_log_buffer = []
        dev.esp_log_downloading = True
        dev._expected_dl_fname = "syslog.txt"
        self._set_dl_status("Requesting syslog...", T["amber"])
        async def _send():
            try:
                await self._enqueue_ble(dev, b"GET_FILE:/syslog.txt")
            except Exception as e:
                self.root.after(0, lambda er=e:
                    self.log(f"[{dev.label}] GET_SYSLOG error: {er}", "err"))
                dev.esp_log_downloading = False
        asyncio.run_coroutine_threadsafe(_send(), self.loop)

    def _save_syslog(self, mac):
        dev = self.devices.get(mac)
        if not dev or not dev.esp_log_buffer: return
        base = self.settings.get("onedrive_folder", "").strip()
        log_folder = os.path.join(base, "LOG") if base and os.path.isdir(base) else self.log_dir
        os.makedirs(log_folder, exist_ok=True)
        fname = f"{dev.label}_syslog_{datetime.now().strftime('%Y%m%d_%H%M%S')}.txt"
        path = os.path.join(log_folder, fname)
        content = "".join(dev.esp_log_buffer)
        # Strip FILE_START / FILE_END framing lines
        lines = []
        for line in content.replace("\r\n", "\n").replace("\r", "\n").split("\n"):
            stripped = line.strip()
            if not stripped: continue
            if any(stripped.startswith(p) for p in
                   ("FILE_START:", "FILE_END", "FILE_NOT_FOUND", "FILE_ERR")):
                continue
            lines.append(stripped)
        if not lines:
            self.log(f"[{dev.label}] Syslog download was empty", "warn"); return
        try:
            with open(path, "w", encoding="utf-8") as f:
                f.write("\n".join(lines) + "\n")
            self.log(f"[{dev.label}] Syslog saved → {path}", "ok")
            self.toast.show(f"Syslog saved: {fname}", "ok")
        except Exception as e:
            self.log(f"[{dev.label}] Syslog save error: {e}", "err")
        dev.esp_log_buffer = []

    # ------------------ PC RECORDING ------------------
    def start_csv(self, mac, custom_name=""):
        dev = self.devices.get(mac)
        if not dev: return
        if dev.is_logging and dev.csv_file:
            try: dev.csv_file.close()
            except Exception: pass
            dev.csv_file = dev.csv_writer = None
            dev.is_logging = False
        base = self.settings.get("onedrive_folder", "").strip()
        log_folder = os.path.join(base, "LOG") if base and os.path.isdir(base) else self.log_dir
        os.makedirs(log_folder, exist_ok=True)
        ts = datetime.now().strftime("%Y%m%d_%H%M%S")
        name = dev.label.replace(" ", "_")
        if custom_name:
            safe = "".join(c for c in custom_name if c.isalnum() or c in "_-. ")
            safe = safe.strip().replace(" ", "_")
            if not safe: safe = f"{name}_{ts}"
            if not safe.lower().endswith(".csv"): safe += ".csv"
            path = os.path.join(log_folder, safe)
        else:
            path = os.path.join(log_folder, f"{name}_{ts}.csv")
        try:
            need_header = not os.path.exists(path)
            mode = "w" if need_header else "a"
            dev.csv_file = open(path, mode, newline="", encoding="utf-8-sig")
            dev.csv_writer = csv.writer(dev.csv_file, delimiter=";")
            if need_header:
                dev.csv_writer.writerow(
                    ["DateTime", "Temp", "Air Humidity", "Soil Humidity", "Device"])
                dev.csv_file.flush()
            dev.is_logging = True
            dev.current_log_path = path
            dev.last_csv_write = None
            # v3.16.10: capture start moment for the statistics popup so we
            # have a fallback time-range when the CSV is empty.
            dev._recording_started_at = datetime.now()
            self.log(f"[{dev.label}] Recording -> {path}", "ok")
            self.toast.show(f"{dev.label}: recording started", "ok")
            self._update_rec_status()
            self._refresh_board_card(mac)
            # v3.16.25: LIVE strip too.
            try: self._refresh_status_indicator(mac)
            except Exception: pass
        except Exception as e:
            self.log(f"[CSV ERR] {e}", "err")

    # v3.16.10: helper used after LOG_STOPPED and from the "Show stats"
    # entry-point.  Opens StatisticsView only when there's something to show.
    def _open_statistics_view(self, mac, csv_path, started_at=None):
        try:
            dev = self.devices.get(mac)
            label = dev.label if dev else "?"

            # Fallback 1: if we don't have a local CSV path (e.g. resumed
            # connection to a plate that was already recording), try to
            # find the freshest CSV for this device in the LOG folder.
            if not csv_path or not os.path.exists(csv_path):
                base = self.settings.get("onedrive_folder", "").strip()
                log_folder = (os.path.join(base, "LOG")
                              if base and os.path.isdir(base)
                              else self.log_dir)
                self.log(f"[STATS] no current path, scanning {log_folder}",
                         "warn")
                best, best_mtime = None, 0
                try:
                    if os.path.isdir(log_folder):
                        for fn in os.listdir(log_folder):
                            if not fn.lower().endswith(".csv"):
                                continue
                            # only files whose name starts with this device label
                            if not fn.startswith(label.replace(" ", "_")):
                                continue
                            fp = os.path.join(log_folder, fn)
                            mt = os.path.getmtime(fp)
                            if mt > best_mtime:
                                best, best_mtime = fp, mt
                except Exception as e:
                    self.log(f"[STATS] scan err: {e}", "err")
                if best:
                    csv_path = best
                    self.log(f"[STATS] using newest CSV: "
                             f"{os.path.basename(best)}", "ok")

            if not csv_path or not os.path.exists(csv_path):
                self.log(f"[STATS] no CSV to analyze for {label}", "warn")
                self.toast.show(
                    f"{label}: stopped — no local CSV found", "warn")
                return

            self.log(f"[STATS] opening stats for "
                     f"{os.path.basename(csv_path)}", "ok")
            StatisticsView(self, mac, csv_path, label=label,
                           started_at=started_at)
        except Exception as e:
            import traceback
            try:
                self.log(f"[STATS] open error: {e}", "err")
                self.log(traceback.format_exc(), "err")
            except Exception: pass

    def stop_csv(self, mac):
        dev = self.devices.get(mac)
        if not dev: return
        # v3.16.10: capture path BEFORE we clear it so the stats popup
        # still has something to read.
        finished_csv = dev.current_log_path
        finished_started = getattr(dev, "_recording_started_at", None)
        if dev.csv_file:
            try: dev.csv_file.flush()
            except Exception: pass
            try: dev.csv_file.close()
            except Exception: pass
            dev.csv_file = dev.csv_writer = None
        dev.is_logging = False
        dev.current_log_path = None
        dev.last_csv_write = None
        self.log(f"[{dev.label}] Recording stopped")
        self._update_rec_status()
        self._refresh_board_card(mac)
        # v3.16.25: LIVE strip flips back to "not recording".
        try: self._refresh_status_indicator(mac)
        except Exception: pass
        # v3.16.10: show statistics window also for PC-only stop path.
        if finished_csv:
            self.root.after(
                300,
                lambda m=mac, p=finished_csv, s=finished_started:
                    self._open_statistics_view(m, p, s))

    def _update_rec_status(self):
        recording = [(d.label, d.remote_interval) for d in self.devices.values() if d.is_logging]
        if recording:
            parts = []
            for label, iv_val in recording:
                iv_label = next((l for l, v in INTERVAL_OPTIONS if v == iv_val),
                                f"{iv_val}s" if iv_val else "")
                iv_txt = f" ({iv_label})" if iv_label else ""
                parts.append(f"REC {label}{iv_txt}")
            self.rec_status_lbl.configure(text="  ".join(parts), fg=T["accent"])
            # v3.16.11: show + start pulsing red dot while recording.
            try:
                self.rec_dot_lbl.configure(text="● ")
                self.anim.pulse(self.rec_dot_lbl, "fg",
                                "#7f1d1d", "#ef4444", period_ms=1100)
            except Exception: pass
        else:
            self.rec_status_lbl.configure(text="No active recordings", fg=T["sub"])
            # v3.16.11: stop the pulse and hide the dot.
            try:
                self.anim.stop_pulse(self.rec_dot_lbl, "fg",
                                     settle_color=T["panel"])
                self.rec_dot_lbl.configure(text=" ", fg=T["panel"])
            except Exception: pass

    # ------------------ ONEDRIVE ------------------
    def upload_to_onedrive(self):
        provider = self.settings.get("cloud_provider", "OneDrive")
        folder = self.settings.get("onedrive_folder", "")
        if not folder or not os.path.isdir(folder):
            folder = filedialog.askdirectory(
                title=f"Select {provider} folder",
                initialdir=os.path.expanduser("~"))
            if not folder: return
            self.settings["onedrive_folder"] = folder
            save_settings(self.settings)
        if not has_internet():
            messagebox.showwarning("No Internet", "No internet connection."); return
        if not os.path.isdir(self.log_dir):
            messagebox.showinfo("Sync", "No log folder found."); return
        self._do_onedrive_sync(folder, silent=False)

    def _do_onedrive_sync(self, folder, silent=False):
        provider = self.settings.get("cloud_provider", "OneDrive")
        self.root.after(0, lambda: self._set_od_status("Syncing...", T["amber"]))
        uploaded = failed = 0
        if os.path.exists(self.database_path):
            try:
                shutil.copy2(self.database_path, os.path.join(folder, "database.csv"))
                uploaded += 1
            except Exception as e:
                self.log(f"[{provider}] database.csv failed: {e}", "err"); failed += 1
        if os.path.isdir(self.log_dir):
            dst = os.path.join(folder, "log")
            os.makedirs(dst, exist_ok=True)
            for fname in os.listdir(self.log_dir):
                if fname.endswith(".csv"):
                    try:
                        shutil.copy2(os.path.join(self.log_dir, fname),
                                     os.path.join(dst, fname))
                        uploaded += 1
                    except Exception as e:
                        self.log(f"[{provider}] {fname} failed: {e}", "err"); failed += 1
        msg = f"Sync complete ({uploaded} files)" if not failed \
              else f"Sync done ({failed} failed)"
        color = T["red"] if failed else T["accent"]
        if not failed: self._last_sync_time = time.time()
        self.log(f"[{provider}] {msg}", "ok" if not failed else "err")
        self.root.after(0, lambda m=msg, c=color: self._set_od_status(m, c))
        if not silent:
            messagebox.showinfo(f"Sync: {provider}",
                f"Synced {uploaded} file(s) to:\n{folder}" +
                (f"\n{failed} error(s)" if failed else ""))

    # ------------------ GRAPHS ------------------
    def _style_ax(self, ax, fig):
        ax.set_facecolor(T["plot_face"])
        fig.set_facecolor(T["plot_bg"])
        ax.tick_params(colors=T["sub"], labelsize=7)
        for s in ax.spines.values(): s.set_edgecolor(T["spine"])
        ax.grid(True, color=T["grid"], alpha=0.6, linestyle="--", linewidth=0.4)

    def _graph_tick(self):
        for mac in list(self.devices.keys()):
            self._redraw_mini(mac)
            if self.active_tab > 0:
                tab_mac = (self.tab_macs[self.active_tab - 1]
                           if self.active_tab - 1 < len(self.tab_macs) else None)
                if tab_mac == mac: self._redraw_big(mac)
        self.root.after(2000, self._graph_tick)

    def _draw_bcast_minichart(self, parent, hist):
        """v3.12.3: render a tiny matplotlib mini-chart for a sleeping
        plate's broadcast history.  hist = [(epoch, T, H, S), ...].
        Pure visualization - data is NEVER saved to CSV."""
        try:
            if not hist or len(hist) < 2:
                return
            mini_fig = Figure(figsize=(3.0, 0.9), facecolor=T["plot_bg"])
            ax = mini_fig.add_subplot(111, facecolor=T["plot_face"])
            self._style_ax(ax, mini_fig)
            xs = list(range(len(hist)))
            ax.plot(xs, [p[1] for p in hist], color=T["red"],
                    linewidth=1.0, alpha=0.9, label="T")
            ax.plot(xs, [p[2] for p in hist], color=T["blue"],
                    linewidth=1.0, alpha=0.9, label="H")
            ax.plot(xs, [p[3] for p in hist], color=T["accent"],
                    linewidth=1.0, alpha=0.9, label="S")
            ax.tick_params(labelsize=6)
            mini_fig.tight_layout(pad=0.4)
            cv = FigureCanvasTkAgg(mini_fig, master=parent)
            cv.get_tk_widget().pack(fill="x", pady=(4, 0))
            cv.draw()
        except Exception as _e:
            pass

    def _redraw_mini(self, mac):
        dev = self.devices.get(mac)
        if not dev or not dev.data_queue: return
        last = getattr(dev, "_mini_last_len", -1)
        if len(dev.data_queue) == last: return
        dev._mini_last_len = len(dev.data_queue)
        try:
            fig = getattr(dev, "_all_fig", None)
            ax  = getattr(dev, "_all_ax",  None)
            cv  = getattr(dev, "_all_canvas", None)
            if not all([fig, ax, cv]): return
            ax.clear(); self._style_ax(ax, fig)
            data = list(dev.data_queue)[-60:]
            for cidx, col in [(1, T["red"]), (2, T["blue"]), (3, T["accent"])]:
                ax.plot([d[cidx] for d in data], color=col, linewidth=1.2, alpha=0.9)
            fig.tight_layout(pad=0.8); cv.draw()
        except Exception: pass

    def _redraw_big(self, mac):
        dev = self.devices.get(mac)
        if not dev or not dev.data_queue: return
        try:
            fig = getattr(dev, "_fig",    None)
            ax  = getattr(dev, "_ax",     None)
            cv  = getattr(dev, "_canvas", None)
            if not all([fig, ax, cv]): return
            tab = self.graph_tab.get(mac, 0)
            colors = [T["red"], T["blue"], T["accent"]]
            labels = ["Temperature (C)", "Air Humidity (%)", "Soil Moisture (%)"]
            ylabels = ["Temperature, °C", "Air humidity, %",
                       "Soil moisture, %"]
            data_all = list(dev.data_queue)
            zoom = self.zoom_level.get(mac, 1.0)
            n_total = len(data_all)
            n_visible = max(2, int(n_total / max(zoom, 0.1)))
            offset = self.pan_offset.get(mac, 0)
            start = max(0, n_total - n_visible - offset)
            end = min(n_total, start + n_visible)
            data = data_all[start:end]
            # Clear ALL axes so Multigraph's secondary axis from a previous
            # render does not leak into the single-metric view.
            try:
                for extra in list(fig.axes):
                    if extra is not ax:
                        fig.delaxes(extra)
            except Exception: pass
            ax.clear(); self._style_ax(ax, fig)

            if tab == 3:
                # ---- Multigraph: all three metrics on shared X ----
                ts = [d[1] for d in data]   # temperature
                hs = [d[2] for d in data]   # humidity
                ss = [d[3] for d in data]   # soil
                # Left axis: temperature in °C.
                ax.plot(ts, color=T["red"], linewidth=1.4,
                        marker="o", markersize=2.5, label="Temp °C")
                ax.set_ylabel("Temperature, °C",
                              color=T["red"], fontsize=9)
                ax.tick_params(axis="y", colors=T["red"])
                # Right axis: humidity + soil in %.
                ax2 = ax.twinx()
                self._style_ax(ax2, fig)
                ax2.plot(hs, color=T["blue"], linewidth=1.4,
                         marker="s", markersize=2.5, label="Hum %")
                ax2.plot(ss, color=T["accent"], linewidth=1.4,
                         marker="^", markersize=2.5, label="Soil %")
                ax2.set_ylabel("Humidity / Soil, %",
                               color=T["sub2"], fontsize=9)
                ax2.set_ylim(0, 100)
                ax.set_title("Multigraph — T (°C) / H (%) / S (%)",
                             color=T["text"], fontsize=10)
                # Combined legend from both axes.
                try:
                    lns1, lbs1 = ax.get_legend_handles_labels()
                    lns2, lbs2 = ax2.get_legend_handles_labels()
                    ax.legend(lns1 + lns2, lbs1 + lbs2,
                              loc="upper left", fontsize=8,
                              facecolor=T["plot_face"],
                              edgecolor=T["grid"], labelcolor=T["text"])
                except Exception: pass
            else:
                # ---- Single metric ----
                col = colors[tab]
                ys = [d[tab + 1] for d in data]
                ax.plot(ys, color=col, linewidth=1.4,
                        marker="o", markersize=3)
                ax.set_title(labels[tab], color=T["text"], fontsize=10)
                ax.set_ylabel(ylabels[tab], color=T["sub2"], fontsize=9)
            ax.set_xlabel("Time (HH:MM:SS)", color=T["sub2"], fontsize=9)

            # Shared X-tick labels: show real timestamps.
            if data:
                step = max(1, len(data) // 7)
                tick_idx = list(range(0, len(data), step))
                if tick_idx[-1] != len(data) - 1:
                    tick_idx.append(len(data) - 1)
                tick_lbls = [data[i][0] for i in tick_idx]
                try:
                    ax.set_xticks(tick_idx)
                    ax.set_xticklabels(tick_lbls, rotation=30,
                                       ha="right", fontsize=8)
                except Exception: pass
            ax.grid(True, color=T["grid"], linewidth=0.6, alpha=0.7)
            fig.tight_layout(pad=1.2); cv.draw()

            # v3.16.20: sync scrollbar thumb with the visible window.
            sb = getattr(dev, "_graph_scrollbar", None)
            if sb is not None and n_total > 0:
                try:
                    first = start / max(1, n_total)
                    last  = end   / max(1, n_total)
                    if last <= first: last = first + 0.01
                    sb.set(first, last)
                except Exception: pass
        except Exception: pass

    # v3.16.20: handle horizontal scrollbar drags / page steps.  Tk
    # passes either ("moveto", fraction) or ("scroll", n, what).
    def _graph_scroll(self, mac, *args):
        dev = self.devices.get(mac)
        if not dev: return
        data_len = len(dev.data_queue)
        zoom = self.zoom_level.get(mac, 1.0)
        n_visible = max(2, int(data_len / max(zoom, 0.1)))
        max_offset = max(0, data_len - n_visible)
        try:
            if args and args[0] == "moveto":
                frac = float(args[1])
                # 0.0 → fully panned-left (older data on screen),
                # 1.0 → showing newest data (offset 0).
                offset = int(round(max_offset * (1.0 - frac)))
            elif args and args[0] == "scroll":
                step = int(args[1])
                what = args[2] if len(args) > 2 else "units"
                current = self.pan_offset.get(mac, 0)
                inc = max(1, n_visible // 4) if what == "pages" \
                      else max(1, n_visible // 20)
                offset = current - step * inc
            else:
                offset = self.pan_offset.get(mac, 0)
            offset = max(0, min(max_offset, offset))
            self.pan_offset[mac] = offset
            self._redraw_big(mac)
        except Exception: pass

    def _switch_graph_tab(self, mac, idx):
        self.graph_tab[mac] = idx
        dev = self.devices.get(mac)
        if dev:
            for i, b in enumerate(getattr(dev, "_graph_btns", [])):
                if i == idx:
                    b.configure(bg=T["blued"], fg=T["blue"])
                else:
                    b.configure(bg=T["card2"], fg=T["sub"])
        self._redraw_big(mac)

    def _zoom_in(self, mac):  self.zoom_level[mac] = min(10, self.zoom_level.get(mac, 1.0) * 1.4); self._redraw_big(mac)
    def _zoom_out(self, mac): self.zoom_level[mac] = max(0.1, self.zoom_level.get(mac, 1.0) / 1.4); self._redraw_big(mac)
    def _reset_zoom(self, mac): self.zoom_level[mac] = 1.0; self.pan_offset[mac] = 0; self._redraw_big(mac)
    # v3.16.20: < / > pan buttons replaced by horizontal scrollbar —
    # _graph_scroll handles all pan input now.  Keep these stubs for
    # backwards-compat with any place that might still call them.
    def _pan_left(self, mac):  self.pan_offset[mac] = self.pan_offset.get(mac, 0) + 20; self._redraw_big(mac)
    def _pan_right(self, mac): self.pan_offset[mac] = max(0, self.pan_offset.get(mac, 0) - 20); self._redraw_big(mac)

    # ------------------ DEVICE TAB ------------------
    def _add_device_tab(self, mac):
        # v3.16.3: prevent duplicate tabs for the same device. The tab can
        # be requested both when the plate is first seen as broadcast-only
        # and again when a real GATT connection succeeds; without this guard
        # the user sees N tabs labeled identically (e.g. "S (030D5)" thrice).
        if mac in self.tab_macs:
            return
        dev = self.devices[mac]
        col = dev.color
        frame = mkframe(self.content, bg=T["bg"])
        self.tab_frames.append(frame)
        self.tab_macs.append(mac)
        self.graph_tab[mac]  = 0
        self.zoom_level[mac] = 1.0
        self.pan_offset[mac] = 0
        hdr = tk.Frame(frame, bg=T["card"]); hdr.pack(fill="x", pady=(0, 6))
        tk.Frame(hdr, bg=col, width=4).pack(side="left", fill="y")
        info = mkframe(hdr, bg=T["card"]); info.pack(side="left", padx=14, pady=10)
        # v3.16.9: name + clearly-visible "Rename" button beside it.
        name_row = mkframe(info, bg=T["card"]); name_row.pack(anchor="w", fill="x")
        nl = tk.Label(name_row, text=dev.display_label, bg=T["card"], fg=T["text"],
                      font=(FONT_FAMILY, 14, "bold"))
        nl.pack(side="left"); setattr(dev, "_name_lbl", nl)
        mkbtn(name_row, "Rename",
              lambda m=mac: self.rename_device(m),
              style="ghost", pady=4, padx=10).pack(side="left", padx=(10, 0))
        tk.Label(info, text=dev.short_addr, bg=T["card"], fg=T["sub"],
                 font=FONT_MONO).pack(anchor="w", pady=(2, 0))

        right = mkframe(hdr, bg=T["card"]); right.pack(side="right", padx=14)
        ll = tk.Label(right, text="", bg=T["card"], fg=T["sub"], font=FONT_XS)
        ll.pack(anchor="e", pady=(0, 4)); setattr(dev, "_last_lbl", ll)
        # v3.13.5: keep Files / Record visible for ghost plates too, but
        # have it open the instructional help popup instead of the
        # recording-config popup. Disconnect button is hidden because
        # there's no real BLE connection to drop.
        # v3.16.19: keep header buttons on one horizontal row.
        btn_row = mkframe(right, bg=T["card"]); btn_row.pack(anchor="e")
        if not getattr(dev, "broadcast_only", False):
            mkbtn(btn_row, "Disconnect",
                  lambda m=mac: self.disconnect_device(m),
                  style="danger", pady=BTN_PADY, width=14
                  ).pack(side="left", padx=(0, 6))
            mkbtn(btn_row, "Files / Record",
                  lambda m=mac: ConnectActionPopup(self, m),
                  style="blue", pady=BTN_PADY, width=14
                  ).pack(side="left")
        else:
            mkbtn(btn_row, "Files / Record",
                  lambda m=mac: self._show_ds_disconnected_help(m),
                  style="amber", pady=BTN_PADY, width=14
                  ).pack(side="left")
            tk.Label(right,
                     text="Plate is in Deep Sleep - press RESET to control",
                     bg=T["card"], fg=T["amber"], font=FONT_XS,
                     justify="right").pack(anchor="e", pady=(4, 0))

        # Metric cards.
        # v3.16.13: strict, fixed-size cards so they NEVER reshuffle.
        # Each card gets a fixed pixel width (using propagate(False) +
        # uniform grid) and an AnimatedNumber widget with top-down
        # slide-in animation + glow halo on value change.
        mr = mkframe(frame, bg=T["bg"]); mr.pack(fill="x", pady=(0, 6))
        # Use grid with uniform="metric" so the three cards stay locked
        # to the exact same width regardless of inner content.
        for col in range(3):
            mr.grid_columnconfigure(col, weight=1, uniform="metric")
        # v3.16.17: display ranges + threshold keys + kind tag for the
        # ZoneGauge widget so it can pick the right status-label set.
        metric_defs = [
            ("Temperature",   "_temp_lbl",  "_temp_bar",
             "C", T["red"],    -10.0, 50.0,
             "alert_temp_low",  "alert_temp_high", "temp"),
            ("Air Humidity",  "_hum_lbl",   "_hum_bar",
             "%", T["blue"],   0.0, 100.0,
             "alert_hum_low",   "alert_hum_high", "humidity"),
            ("Soil Moisture", "_soil_lbl",  "_soil_bar",
             "%", T["accent"], 0.0, 100.0,
             "alert_soil_low",  "alert_soil_high", "soil"),
        ]
        for i, (metric, attr, bar_attr, unit, mc,
                vmin, vmax, lo_key, hi_key, kind) in enumerate(metric_defs):
            card = tk.Frame(mr, bg=T["card"], height=176)
            card.grid(row=0, column=i, sticky="nsew", padx=4)
            card.grid_propagate(False)
            card.grid_columnconfigure(0, weight=1)
            card.grid_columnconfigure(1, weight=0)
            card.grid_rowconfigure(0, weight=1)

            # ----- LEFT column: title + animated number -----
            left = tk.Frame(card, bg=T["card"])
            left.grid(row=0, column=0, sticky="nsw")
            tk.Label(left, text=metric.upper(), bg=T["card"], fg=T["sub"],
                     font=(FONT_FAMILY, 8, "bold")
                     ).pack(anchor="w", padx=12, pady=(12, 2))
            vr = mkframe(left, bg=T["card"]); vr.pack(anchor="w", padx=12)
            # v3.16.18: narrower AnimatedNumber so the right column has
            # room for the ZoneGauge without overlapping.
            vl = AnimatedNumber(vr, width=130, height=58,
                                font=(FONT_MONO_FAMILY, 30, "bold"),
                                fg=mc, bg=T["card"],
                                direction="down")
            vl.pack(side="left")
            vl.configure(text="--")
            tk.Label(vr, text=unit, bg=T["card"], fg=T["sub"],
                     font=(FONT_FAMILY, 13)
                     ).pack(side="left", anchor="s", pady=8)
            setattr(dev, attr, vl)

            # ----- RIGHT column: zone gauge -----
            s_low  = self.settings.get(lo_key)
            s_high = self.settings.get(hi_key)
            gauge = ZoneGauge(card, width=124, height=148,
                              vmin=vmin, vmax=vmax,
                              low=s_low, high=s_high,
                              kind=kind, bg=T["card"])
            gauge.grid(row=0, column=1, sticky="nse",
                       padx=(0, 8), pady=4)
            setattr(dev, bar_attr, gauge)

            tk.Frame(card, bg=mc, height=2).grid(row=1, column=0,
                                                  columnspan=2, sticky="ew")

        # v3.13.0: status indicator strip — sits between metric cards and
        # graph. Two states:
        #   LIVE - CONNECTED       (green)        when dev is actually
        #                                          connected via GATT and
        #                                          getting real-time notify
        #                                          updates.
        #   BROADCAST DATA          (orange)      when dev.broadcast_only is
        #                                          True — data is captured
        #                                          passively from the
        #                                          plate's 0xFFFF DS-cycle
        #                                          adverts; updated each
        #                                          time the plate wakes
        #                                          from Deep Sleep.
        # The label gets re-styled by _refresh_status_indicator() on every
        # broadcast / connect / disconnect event.
        sind = tk.Frame(frame, bg=T["bg"])
        sind.pack(fill="x", padx=4, pady=(0, 6))
        status_lbl = tk.Label(
            sind, text="...", anchor="w",
            bg=T["accentd"], fg=T["accent"],
            font=(FONT_FAMILY, 10, "bold"), padx=12, pady=6)
        status_lbl.pack(fill="x")
        setattr(dev, "_status_indicator", status_lbl)
        # Phase tracker for blink animation (broadcast_only state).
        setattr(dev, "_status_blink_phase", 0)

        # Graph.
        gp = tk.Frame(frame, bg=T["card"]); gp.pack(fill="both", expand=True, pady=(0, 6))

        # v3.16.20: BIG metric tabs — 4 wide buttons spanning the full
        # graph width (Temperature / Humidity / Soil / Multigraph).
        tabs_row = mkframe(gp, bg=T["card"])
        tabs_row.pack(fill="x", padx=12, pady=(10, 6))
        for col in range(4):
            tabs_row.grid_columnconfigure(col, weight=1, uniform="gtab")
        gbtns = []
        for i, name in enumerate(["Temperature", "Humidity", "Soil", "Multigraph"]):
            b = tk.Label(tabs_row, text=name,
                         bg=T["blued"] if i == 0 else T["card2"],
                         fg=T["blue"] if i == 0 else T["sub"],
                         font=(FONT_FAMILY, 11, "bold"),
                         relief="flat", cursor="hand2", pady=10)
            b.grid(row=0, column=i, sticky="ew",
                   padx=(0 if i == 0 else 4, 0))
            b.bind("<Button-1>",
                   lambda e, idx=i, m=mac: self._switch_graph_tab(m, idx))
            gbtns.append(b)
        setattr(dev, "_graph_btns", gbtns)

        # Zoom controls — pan handled by scrollbar below, so no < > here.
        zoom_row = mkframe(gp, bg=T["card"])
        zoom_row.pack(fill="x", padx=12, pady=(0, 4))
        mklabel(zoom_row, "GRAPH", fg=T["sub"], font=(FONT_FAMILY, 8, "bold"),
                bg=T["card"]).pack(side="left", padx=(0, 10))
        for lbl, cmd in [("+", lambda m=mac: self._zoom_in(m)),
                         ("−", lambda m=mac: self._zoom_out(m)),
                         ("Reset", lambda m=mac: self._reset_zoom(m))]:
            _b = tk.Label(zoom_row, text=lbl, bg=T["card2"], fg=T["sub2"],
                          font=FONT_SM, relief="flat", cursor="hand2",
                          padx=12, pady=6)
            _b.pack(side="left", padx=(0, 4))
            _b.bind("<Button-1>", lambda e, c=cmd: c())

        fig = Figure(figsize=(9, 3.0), facecolor=T["plot_bg"])
        ax  = fig.add_subplot(111, facecolor=T["plot_face"])
        self._style_ax(ax, fig); fig.tight_layout(pad=1.5)
        canvas = FigureCanvasTkAgg(fig, master=gp)
        canvas.get_tk_widget().pack(fill="both", expand=True,
                                    padx=12, pady=(0, 2))
        setattr(dev, "_fig", fig); setattr(dev, "_ax", ax); setattr(dev, "_canvas", canvas)
        # v3.16.20: horizontal scrollbar replaces < / > pan buttons.
        sb = ttk.Scrollbar(gp, orient="horizontal",
                           command=lambda *a, m=mac: self._graph_scroll(m, *a))
        sb.pack(fill="x", padx=12, pady=(0, 10))
        setattr(dev, "_graph_scrollbar", sb)

        self._rebuild_all_tab(); self._rebuild_tab_buttons(); self._rebuild_boards()

    def _rebuild_all_tab(self):
        for w in self.all_frame.winfo_children(): w.destroy()
        if not self.devices:
            mklabel(self.all_frame,
                    text="No devices connected.\nPress Scan.",
                    fg=T["sub"], font=(FONT_FAMILY, 14), bg=T["bg"]).pack(expand=True)
            return
        bar = mkframe(self.all_frame, bg=T["panel"]); bar.pack(fill="x", pady=(0, 8))
        mklabel(bar, f"{len(self.devices)} device(s) connected",
                fg=T["sub2"], font=FONT_SM, bg=T["panel"]).pack(side="left", padx=12, pady=6)
        grid = mkframe(self.all_frame, bg=T["bg"]); grid.pack(fill="both", expand=True)
        for mac, dev in self.devices.items():
            cf = tk.Frame(grid, bg=T["card"])
            cf.pack(side="left", fill="both", expand=True, padx=4)
            hd = tk.Frame(cf, bg=T["card2"]); hd.pack(fill="x")
            tk.Frame(hd, bg=dev.color, width=4).pack(side="left", fill="y")
            tk.Label(hd, text=dev.display_label, bg=T["card2"], fg=T["text"],
                     font=(FONT_FAMILY, 11, "bold")).pack(side="left", padx=10, pady=8)
            mkbtn(cf, "Files / Record",
                  lambda m=mac: ConnectActionPopup(self, m),
                  style="blue", pady=BTN_PADY).pack(fill="x", padx=8, pady=(6, 0))
            mrow = mkframe(cf, bg=T["card"]); mrow.pack(fill="x", padx=8, pady=8)
            for metric, attr, unit, mc in [
                ("TEMP", "_all_temp", "C", T["red"]),
                ("HUM",  "_all_hum",  "%", T["blue"]),
                ("SOIL", "_all_soil", "%", T["accent"]),
            ]:
                me = tk.Frame(mrow, bg=T["card2"])
                me.pack(side="left", fill="both", expand=True, padx=2)
                tk.Label(me, text=metric, bg=T["card2"], fg=T["sub"],
                         font=(FONT_FAMILY, 7, "bold")).pack(anchor="w", padx=8, pady=(6, 0))
                # v3.16.12: AnimatedNumber instead of a plain Label —
                # gives Apple-style slide-up + glow on value change, and
                # fixes the layout shift when "⚠ " prefix is added.
                vl = AnimatedNumber(me, width=110, height=36,
                                    font=(FONT_MONO_FAMILY, 22, "bold"),
                                    fg=mc, bg=T["card2"])
                vl.pack(anchor="w", padx=8)
                vl.configure(text="--")
                tk.Label(me, text=unit, bg=T["card2"], fg=T["sub"],
                         font=(FONT_FAMILY, 9)).pack(anchor="w", padx=8, pady=(0, 6))
                setattr(dev, attr, vl)
            mini_fig = Figure(figsize=(3, 1.2), facecolor=T["plot_bg"])
            mini_ax = mini_fig.add_subplot(111, facecolor=T["plot_face"])
            self._style_ax(mini_ax, mini_fig); mini_fig.tight_layout(pad=0.5)
            mc = FigureCanvasTkAgg(mini_fig, master=cf)
            mc.get_tk_widget().pack(fill="x", padx=8, pady=(0, 8))
            setattr(dev, "_all_fig", mini_fig); setattr(dev, "_all_ax", mini_ax)
            setattr(dev, "_all_canvas", mc)

    # ------------------ SETTINGS DIALOG (slim) ------------------
    def open_settings(self):
        pop = tk.Toplevel(self.root)
        pop.title("Settings"); pop.configure(bg=T["panel"])
        # v3.12.3: dialog is RESIZABLE so user can grow it; minimum width
        # keeps content fully visible.
        pop.resizable(False, True); pop.grab_set()
        center_popup(pop, 560, 620, self.root)
        try: pop.minsize(560, 360)
        except Exception: pass

        tk.Label(pop, text="  Settings",
                 bg=T["accentd"],
                 fg="#ffffff" if T.get("name") != "light" else T["accent"],
                 font=(FONT_FAMILY, 12, "bold"),
                 pady=12, anchor="w").pack(side="top", fill="x")

        # v3.12.3: footer is packed BEFORE the scrollable area so it stays
        # pinned at the bottom regardless of window height.
        footer = mkframe(pop, bg=T["panel"]); footer.pack(side="bottom", fill="x")
        tk.Frame(footer, bg=T["border"], height=1).pack(fill="x")
        btn_row = mkframe(footer, bg=T["panel"]); btn_row.pack(fill="x", padx=20, pady=12)

        # v3.12.3: scrollable content area (Canvas + vertical Scrollbar)
        # so the Email / Wi-Fi / Theme sections remain reachable on small
        # screens. All section widgets are parented to `body` (the inner
        # frame), which is hosted inside `outer_canvas`.
        scroll_holder = mkframe(pop, bg=T["panel"])
        scroll_holder.pack(side="top", fill="both", expand=True)
        outer_canvas = tk.Canvas(scroll_holder, bg=T["panel"],
                                 highlightthickness=0, bd=0)
        outer_canvas.pack(side="left", fill="both", expand=True)
        sb = ttk.Scrollbar(scroll_holder, orient="vertical",
                           command=outer_canvas.yview)
        sb.pack(side="right", fill="y")
        outer_canvas.configure(yscrollcommand=sb.set)
        body = mkframe(outer_canvas, bg=T["panel"])
        body_window = outer_canvas.create_window((0, 0), window=body,
                                                  anchor="nw")
        def _on_inner_configure(_e):
            try:
                outer_canvas.configure(scrollregion=outer_canvas.bbox("all"))
            except Exception: pass
        def _on_outer_configure(e):
            # Make inner frame match canvas width so labels wrap correctly.
            try:
                outer_canvas.itemconfig(body_window, width=e.width)
            except Exception: pass
        body.bind("<Configure>", _on_inner_configure)
        outer_canvas.bind("<Configure>", _on_outer_configure)
        # Mouse wheel scroll (Win/Mac use <MouseWheel>, Linux uses Button-4/5).
        def _on_wheel(e):
            try:
                if hasattr(e, "delta") and e.delta:
                    outer_canvas.yview_scroll(int(-e.delta / 120), "units")
                elif getattr(e, "num", None) == 4:
                    outer_canvas.yview_scroll(-1, "units")
                elif getattr(e, "num", None) == 5:
                    outer_canvas.yview_scroll(1, "units")
            except Exception: pass
        outer_canvas.bind_all("<MouseWheel>", _on_wheel)
        outer_canvas.bind_all("<Button-4>", _on_wheel)
        outer_canvas.bind_all("<Button-5>", _on_wheel)
        def _unbind_wheel(_e=None):
            try:
                outer_canvas.unbind_all("<MouseWheel>")
                outer_canvas.unbind_all("<Button-4>")
                outer_canvas.unbind_all("<Button-5>")
            except Exception: pass
        pop.bind("<Destroy>", _unbind_wheel)
        # Inner padding for content (wrapped in an extra padding frame).
        # tk.Frame itself does not accept padx/pady config keys, so we
        # simulate padding by rebuilding `body` as a padded child frame.
        # Re-parent an inner padded frame inside `body` and route all
        # subsequent widgets to it via reassignment.
        _pad_inner = tk.Frame(body, bg=T["panel"])
        _pad_inner.pack(fill="both", expand=True, padx=20, pady=12)
        body = _pad_inner

        def section(t):
            tk.Label(body, text=t, bg=T["panel"], fg=T["accent"],
                     font=(FONT_FAMILY, 8, "bold")).pack(anchor="w", pady=(14, 2))
            divider(body, "h", T["border2"]).pack(fill="x")
        def row(label_text, widget_fn, hint=None):
            r = mkframe(body, bg=T["panel"]); r.pack(fill="x", pady=4)
            lc = mkframe(r, bg=T["panel"]); lc.pack(side="left", fill="y")
            tk.Label(lc, text=label_text, bg=T["panel"], fg=T["sub2"],
                     font=FONT_SM, anchor="w", width=24).pack(anchor="w")
            if hint:
                tk.Label(lc, text=hint, bg=T["panel"], fg=T["sub"],
                         font=FONT_XS, anchor="w", wraplength=240).pack(anchor="w")
            widget_fn(r)

        # Theme
        section("APPEARANCE")
        theme_var = tk.StringVar(value=self.settings.get("theme", "dark"))
        def make_theme(r):
            cb = ttk.Combobox(r, textvariable=theme_var,
                              values=["dark", "light"],
                              state="readonly", font=FONT_SM, width=14)
            cb.pack(side="right")
        row("Theme:", make_theme, hint="Restart required.")

        # Targets
        section("BLE SCANNER")
        names_var = tk.StringVar(value=", ".join(sorted(TARGET_NAMES)))
        def make_names(r):
            tk.Entry(r, textvariable=names_var, width=20, font=FONT_SM,
                     bg=T["card2"], fg=T["text"], insertbackground=T["text"],
                     relief="flat", highlightthickness=1,
                     highlightbackground=T["border"], highlightcolor=T["accent"],
                     bd=0).pack(side="right")
        row("Target BLE names:", make_names,
            hint="Comma-separated (e.g. S, S1, S2)")

        # Cloud
        section("CLOUD FOLDER")
        od_var = tk.StringVar(value=self.settings.get("onedrive_folder", ""))
        provider_var = tk.StringVar(value=self.settings.get("cloud_provider", "OneDrive"))
        def make_provider(r):
            cb = ttk.Combobox(r, textvariable=provider_var,
                              values=["OneDrive", "Google Drive", "Dropbox",
                                      "Yandex Disk", "iCloud Drive", "Other"],
                              state="readonly", font=FONT_SM, width=14)
            cb.pack(side="right")
        row("Cloud provider:", make_provider)
        def make_od(r):
            def browse():
                d = filedialog.askdirectory(title="Select cloud folder",
                                            initialdir=os.path.expanduser("~"))
                if d: od_var.set(d)
            mkbtn(r, "Browse...", browse, style="ghost", pady=5).pack(side="right")
            tk.Entry(r, textvariable=od_var, width=22, font=FONT_XS,
                     bg=T["card2"], fg=T["text"], insertbackground=T["text"],
                     relief="flat", highlightthickness=1,
                     highlightbackground=T["border"], highlightcolor=T["accent"],
                     bd=0).pack(side="right", padx=4)
        row("Folder path:", make_od)

        # Sync
        section("SYNC OPTIONS")
        auto_dl_var   = tk.BooleanVar(value=self.settings.get("auto_download", True))
        auto_sync_var = tk.BooleanVar(value=self.settings.get("auto_sync", True))
        def make_auto_dl(r):
            tk.Checkbutton(r, variable=auto_dl_var, bg=T["panel"],
                           selectcolor=T["accentd"], activebackground=T["panel"],
                           fg=T["text"], font=FONT_SM, cursor="hand2").pack(side="right")
        def make_auto_sync(r):
            tk.Checkbutton(r, variable=auto_sync_var, bg=T["panel"],
                           selectcolor=T["accentd"], activebackground=T["panel"],
                           fg=T["text"], font=FONT_SM, cursor="hand2").pack(side="right")
        row("Auto-download on connect:", make_auto_dl)
        row("Auto-sync to cloud:", make_auto_sync)

        # v3.13.7: log-tab visibility toggles. Both default ON. When
        # disabled the corresponding tab button + text widget are hidden.
        section("LOG TABS")
        show_prog_var = tk.BooleanVar(
            value=self.settings.get("show_program_log", True))
        show_bcast_var = tk.BooleanVar(
            value=self.settings.get("show_broadcast_log", True))
        def make_show_prog(r):
            tk.Checkbutton(r, variable=show_prog_var, bg=T["panel"],
                           selectcolor=T["accentd"],
                           activebackground=T["panel"],
                           fg=T["text"], font=FONT_SM,
                           cursor="hand2").pack(side="right")
        def make_show_bcast(r):
            tk.Checkbutton(r, variable=show_bcast_var, bg=T["panel"],
                           selectcolor=T["accentd"],
                           activebackground=T["panel"],
                           fg=T["text"], font=FONT_SM,
                           cursor="hand2").pack(side="right")
        row("Show Program Log tab:", make_show_prog)
        row("Show Broadcast Log tab:", make_show_bcast)

        # v3.13.14: persistent broadcast CSV (works while plate is in
        # Deep Sleep — no need to wake it to keep accumulating data).
        section("BROADCAST DATA PERSISTENCE")
        save_bc_var = tk.BooleanVar(
            value=self.settings.get("save_broadcast_csv", True))
        def make_save_bc(r):
            tk.Checkbutton(r, variable=save_bc_var, bg=T["panel"],
                           selectcolor=T["accentd"],
                           activebackground=T["panel"],
                           fg=T["text"], font=FONT_SM,
                           cursor="hand2").pack(side="right")
        row("Save broadcasts to <label>_broadcast.csv:", make_save_bc)
        tk.Label(body,
                 text=("Continuously appends T/H/S broadcast packets to a "
                       "local CSV. Survives program restarts and works "
                       "while the plate is in Deep Sleep — no need to "
                       "wake it. Stored alongside the regular "
                       "plate-side log files."),
                 bg=T["panel"], fg=T["sub"], font=FONT_XS,
                 justify="left", wraplength=500,
                 anchor="w").pack(fill="x", pady=(2, 6))

        # v3.12.1: ALERT THRESHOLDS section removed from Settings —
        # alert thresholds are configured in the RecordingWizard per-device.
        # Keep an empty dict so the apply() handler stays a no-op without crashing.
        thresh_vars = {}

        # v3.16.31: Board capacity (slots in sidebar)
        section("BOARD CAPACITY")
        max_boards_var = tk.IntVar(value=int(self.settings.get("max_boards", 4)))
        def make_max_boards(r):
            sp = tk.Spinbox(r, from_=0, to=8, width=5,
                            textvariable=max_boards_var,
                            font=FONT_SM, bg=T["card2"], fg=T["text"],
                            insertbackground=T["text"], relief="flat",
                            highlightthickness=1,
                            highlightbackground=T["border"],
                            highlightcolor=T["accent"], bd=0)
            sp.pack(side="right")
        row("Sidebar board slots:", make_max_boards,
            hint="Number of placeholder slots in the sidebar (0--8). "
                 "BLE hardware on most laptops supports max ~7 concurrent "
                 "connections (Windows: 7, macOS: 7--10).")

        # v3.16.31: Wi-Fi mode toggle (Unified vs Individual)
        section("WI-FI / E-MAIL MODE")
        wifi_mode_var = tk.StringVar(value=self.settings.get("wifi_mode", "unified"))
        # Hold a reference to the email section frame so we can hide/show it
        email_section_frame = mkframe(body, bg=T["panel"])
        def _refresh_wifi_visibility(*_):
            try:
                if wifi_mode_var.get() == "individual":
                    email_section_frame.pack_forget()
                else:
                    email_section_frame.pack(fill="x")
            except Exception: pass
        def make_unified(r):
            rb = tk.Radiobutton(r, text="Unified (one profile for all boards)",
                                variable=wifi_mode_var, value="unified",
                                bg=T["panel"], fg=T["text"],
                                selectcolor=T["accentd"],
                                activebackground=T["panel"],
                                font=FONT_SM, cursor="hand2",
                                command=_refresh_wifi_visibility)
            rb.pack(anchor="w")
        def make_individual(r):
            rb = tk.Radiobutton(r, text="Individual (per-board profile via device popup)",
                                variable=wifi_mode_var, value="individual",
                                bg=T["panel"], fg=T["text"],
                                selectcolor=T["accentd"],
                                activebackground=T["panel"],
                                font=FONT_SM, cursor="hand2",
                                command=_refresh_wifi_visibility)
            rb.pack(anchor="w")
        row_mode = mkframe(body, bg=T["panel"]); row_mode.pack(fill="x", pady=4)
        rmode_left = mkframe(row_mode, bg=T["panel"]); rmode_left.pack(side="left", fill="y")
        tk.Label(rmode_left, text="Mode:", bg=T["panel"], fg=T["sub2"],
                 font=FONT_SM, anchor="w", width=24).pack(anchor="w")
        rmode_right = mkframe(row_mode, bg=T["panel"]); rmode_right.pack(side="left", fill="x", expand=True)
        make_unified(rmode_right)
        make_individual(rmode_right)
        tk.Label(body,
                 text=("Unified — Wi-Fi & e-mail credentials below are pushed "
                       "to every connected board.\n"
                       "Individual — credentials are hidden here; each board "
                       "configures its own profile through its device window."),
                 bg=T["panel"], fg=T["sub"], font=FONT_XS,
                 justify="left", wraplength=500, anchor="w").pack(fill="x", pady=(2, 4))

        email_section_frame.pack(fill="x")
        # v3.10.2: Email Notifications section (now wrapped in email_section_frame
        # so we can hide it when Individual mode is selected).
        # NOTE: every subsequent widget should be packed into email_section_frame
        # via the helper below instead of `body`.
        _real_body = body
        body = email_section_frame  # re-route subsequent rows
        section("EMAIL NOTIFICATIONS (hardware-side)")
        # v3.12.3: prominent banner so user understands email path works
        # in BOTH Normal and Deep Sleep modes.
        _email_banner = mkframe(body, bg=T["accentd"])
        _email_banner.pack(fill="x", pady=(2, 6))
        tk.Label(_email_banner,
                 text=("  Email alerts work both in Normal AND Deep Sleep "
                       "modes — plate connects to Wi-Fi briefly when "
                       "threshold breached."),
                 bg=T["accentd"],
                 fg="#ffffff" if T.get("name") != "light" else T["accent"],
                 font=(FONT_FAMILY, 9, "bold"),
                 wraplength=480, justify="left",
                 anchor="w", padx=8, pady=8).pack(fill="x")
        ea_var    = tk.BooleanVar(value=self.settings.get("email_alerts_enabled", False))
        ssid_var  = tk.StringVar(value=self.settings.get("wifi_ssid", ""))
        wpass_var = tk.StringVar(value=self.settings.get("wifi_pass", ""))
        sender_var = tk.StringVar(value=self.settings.get("email_from", "")
                                  or self.settings.get("smtp_user", ""))
        epass_var = tk.StringVar(value=self.settings.get("smtp_pass", ""))
        recip_var = tk.StringVar(value=self.settings.get("email_to", "")
                                 or sender_var.get())

        def make_ea(r):
            tk.Checkbutton(r, variable=ea_var, bg=T["panel"],
                           selectcolor=T["accentd"], activebackground=T["panel"],
                           fg=T["text"], font=FONT_SM, cursor="hand2").pack(side="right")
        row("Email alerts on threshold breach:", make_ea,
            hint="Plate connects to Wi-Fi and sends email when sensor crosses threshold")

        def make_entry(var, show=None, w=24):
            def fn(r):
                e = tk.Entry(r, textvariable=var, font=FONT_SM, width=w,
                             bg=T["card2"], fg=T["text"],
                             insertbackground=T["text"], relief="flat",
                             highlightthickness=1,
                             highlightbackground=T["border"],
                             highlightcolor=T["accent"], bd=0)
                if show: e.configure(show=show)
                e.pack(side="right")
            return fn
        row("Wi-Fi SSID:",         make_entry(ssid_var), hint="ESP32 connects to this network when alert fires")
        row("Wi-Fi password:",     make_entry(wpass_var, show="•"))
        row("Sender email:",       make_entry(sender_var),
            hint="Account ESP32 logs into (Gmail/Outlook/iCloud/Yahoo/Yandex/Mail.ru)")
        row("Sender app password:", make_entry(epass_var, show="•"),
            hint="Gmail/iCloud: create APP PASSWORD (NOT main password)")
        row("Recipient email:",    make_entry(recip_var),
            hint="Where alerts arrive. Defaults to Sender if empty.")

        smtp_info_var = tk.StringVar(value="")
        def update_smtp_info(*_):
            host, port = auto_smtp_for(sender_var.get().strip())
            if host:
                smtp_info_var.set(f"  SMTP: {host}:{port}  (auto-detected)")
            elif "@" in sender_var.get():
                smtp_info_var.set("  Unknown email provider - only Gmail/Outlook/iCloud/Yahoo/Yandex/Mail.ru")
            else:
                smtp_info_var.set("")
        sender_var.trace_add("write", update_smtp_info)
        update_smtp_info()
        tk.Label(body, textvariable=smtp_info_var, bg=T["panel"], fg=T["sub"],
                 font=FONT_XS, anchor="w", justify="left").pack(fill="x", pady=(2,4))

        # Test email button + status indicator
        et_frame = mkframe(body, bg=T["panel"]); et_frame.pack(fill="x", pady=(4, 4))
        et_status_var = tk.StringVar()
        def _refresh_et_status():
            st = self.settings.get("email_test_status", "none")
            last = self.settings.get("email_last_test", "")
            mapping = {
                "none":  "Not configured",
                "saved": "Saved - not tested yet",
                "ok":    f"Login OK ({last[:16]})" if last else "Login OK",
                "fail":  f"Login FAILED ({last[:16]})" if last else "Login FAILED",
            }
            et_status_var.set(mapping.get(st, mapping["none"]))
        _refresh_et_status()
        self._email_refresh_status = _refresh_et_status
        tk.Label(et_frame, textvariable=et_status_var, bg=T["panel"],
                 fg=T["sub"], font=FONT_SM, anchor="w").pack(side="left", fill="x", expand=True)

        def do_test_email():
            sender_addr = sender_var.get().strip()
            recip_addr  = recip_var.get().strip() or sender_addr
            host, port  = auto_smtp_for(sender_addr)
            if not (sender_addr and "@" in sender_addr):
                self.toast.show("Sender email invalid", "err"); return
            if not host:
                self.toast.show("Unknown sender domain (Gmail/Outlook/iCloud/...)", "err"); return
            if not epass_var.get():
                self.toast.show("App password is empty", "err"); return
            if not ssid_var.get().strip():
                self.toast.show("Wi-Fi SSID required", "err"); return
            connected = [d for d in self.devices.values() if d.connected]
            if not connected:
                self.toast.show("No connected plate to test from", "warn"); return
            target_dev = connected[0]
            # Persist creds first so push helper has them
            self.settings["email_alerts_enabled"] = True
            self.settings["wifi_ssid"]  = ssid_var.get().strip()
            self.settings["wifi_pass"]  = wpass_var.get()
            self.settings["email_from"] = sender_addr
            self.settings["email_to"]   = recip_addr
            self.settings["smtp_user"]  = sender_addr
            self.settings["smtp_pass"]  = epass_var.get()
            self.settings["smtp_host"]  = host
            self.settings["smtp_port"]  = port
            self.settings["email_test_status"] = "saved"
            save_settings(self.settings)
            _refresh_et_status()
            self.log(f"[EMAIL] Test from {target_dev.label}: {sender_addr} -> {recip_addr}", "warn")
            async def _do():
                await self._push_email_config_to_dev(target_dev)
                await asyncio.sleep(0.4)
                await self._enqueue_ble(target_dev, b"EMAIL:TEST")
            asyncio.run_coroutine_threadsafe(_do(), self.loop)
            self.toast.show(f"Test sent - check {recip_addr} in 30s", "warn")
        mkbtn(et_frame, "  Test Email  ", do_test_email,
              style="primary", pady=4).pack(side="right", padx=(8, 0))

        # v3.16.31: restore body to outer container after email frame so
        # any future widgets added below this point go into _real_body.
        body = _real_body
        # Apply initial visibility based on current mode setting.
        _refresh_wifi_visibility()

        # v3.12.3: footer was packed earlier (before scroll area).
        def apply():
            new_names = {n.strip() for n in names_var.get().split(",") if n.strip()}
            if new_names:
                TARGET_NAMES.clear(); TARGET_NAMES.update(new_names)
                self.settings["target_names"] = list(TARGET_NAMES)
            self.settings["onedrive_folder"] = od_var.get().strip()
            self.settings["cloud_provider"]  = provider_var.get().strip()
            self.settings["auto_download"]   = auto_dl_var.get()
            self.settings["auto_sync"]       = auto_sync_var.get()
            # v3.13.7: log tab visibility.
            self.settings["show_program_log"]   = show_prog_var.get()
            self.settings["show_broadcast_log"] = show_bcast_var.get()
            try: self._switch_log_tab(self._log_active_tab)
            except Exception: pass
            # v3.13.14: broadcast-CSV persistence.
            self.settings["save_broadcast_csv"] = save_bc_var.get()
            for k, v in thresh_vars.items():
                try: self.settings[k] = v.get()
                except Exception: pass
            # v3.10.2: persist email/wifi/alert creds and push to plates
            self.settings["email_alerts_enabled"] = ea_var.get()
            self.settings["wifi_ssid"] = ssid_var.get().strip()
            self.settings["wifi_pass"] = wpass_var.get()
            sender_addr = sender_var.get().strip()
            recip_addr  = recip_var.get().strip() or sender_addr
            self.settings["email_from"] = sender_addr
            self.settings["smtp_user"]  = sender_addr
            self.settings["smtp_pass"]  = epass_var.get()
            self.settings["email_to"]   = recip_addr
            host, port = auto_smtp_for(sender_addr)
            if host:
                self.settings["smtp_host"] = host
                self.settings["smtp_port"] = port
            if sender_addr and epass_var.get() and self.settings.get("email_test_status", "none") == "none":
                self.settings["email_test_status"] = "saved"
            # v3.16.31: persist board capacity + wifi mode
            try:
                self.settings["max_boards"] = max(0, min(8, int(max_boards_var.get())))
            except Exception:
                pass
            try:
                self.settings["wifi_mode"] = wifi_mode_var.get()
            except Exception:
                pass
            old_theme = self.settings.get("theme", "dark")
            new_theme = theme_var.get()
            self.settings["theme"] = new_theme
            save_settings(self.settings)
            # v3.16.31: rebuild boards sidebar to reflect new slot count
            try: self._rebuild_boards()
            except Exception: pass
            try:
                dbg(f"[SETTINGS] saved fields=email/wifi/thresholds "
                    f"email_alerts_enabled={ea_var.get()}")
            except Exception: pass
            self._refresh_cloud_btn()
            # Push to all connected plates if alerts enabled
            pushed_count = 0
            if ea_var.get() and sender_addr and epass_var.get():
                for _dev in list(self.devices.values()):
                    if _dev.connected:
                        try:
                            asyncio.run_coroutine_threadsafe(
                                self._push_email_config_to_dev(_dev), self.loop)
                            pushed_count += 1
                        except Exception: pass
                if pushed_count > 0:
                    self.toast.show(f"Email config pushed to {pushed_count} plate(s)", "ok")
                    self.log(f"[SETTINGS] Email config pushed to {pushed_count} device(s)", "ok")
                else:
                    # v3.12.1: explicit toast when user saves with creds but no plates online
                    self.toast.show("Email config saved locally, no devices connected", "warn")
                    self.log("[SETTINGS] Email creds saved locally — no connected devices to push to", "warn")
                try:
                    dbg(f"[EMAIL-PUSH] save flow: pushed_to={pushed_count} devices")
                except Exception: pass
            pop.destroy()
            if new_theme != old_theme:
                if messagebox.askyesno("Restart required",
                    f"Theme changed to '{new_theme}'.  Restart now?"):
                    self._restart_app()
        mkbtn(btn_row, "  Save  ", apply, style="success").pack(side="right")
        mkbtn(btn_row, "Cancel", pop.destroy, style="ghost").pack(side="right", padx=(0, 8))

    # ------------------ MISC ------------------
    def open_global_file_manager(self):
        GlobalFileManager(self)

    # v3.16.10: manual entry — pick a CSV and view stats on demand.
    def open_statistics_picker(self):
        base = self.settings.get("onedrive_folder", "").strip()
        log_folder = (os.path.join(base, "LOG")
                      if base and os.path.isdir(base)
                      else self.log_dir)
        path = filedialog.askopenfilename(
            title="Pick recording CSV",
            initialdir=log_folder,
            filetypes=[("CSV files", "*.csv"), ("All files", "*.*")])
        if not path: return
        try:
            StatisticsView(self, mac=None, csv_path=path,
                           label=os.path.basename(path))
        except Exception as e:
            self.log(f"[STATS] open error: {e}", "err")

    def get_last_dl_time(self, mac):
        return self._last_dl_time.get(mac)

    def _refresh_tab_status_info(self, mac):
        # Lightweight - the main board card carries the live state.  Tab keeps
        # only "data N sec ago" label which is updated in _timeout_tick.
        return

    def _tab_status_tick(self):
        for mac in list(self.devices.keys()):
            self._refresh_board_card(mac)
        self.root.after(5000, self._tab_status_tick)

    def _status_poll_tick(self):
        # Spec point 9: every 10 seconds while connected, send GET_STATUS.
        for mac, dev in list(self.devices.items()):
            if dev.connected and dev.client:
                asyncio.run_coroutine_threadsafe(
                    self._enqueue_ble(dev, b"GET_STATUS"), self.loop)
        self.root.after(10_000, self._status_poll_tick)

    def _pulse_status_badges(self):
        """v3.16.3: 600ms tick that pulses the ●/○ dot in status badges of
        all currently-connected devices, giving the user an unmistakable
        visual cue that the BLE link is live (and that the program isn't
        frozen). The cycle alternates only the dot character — surrounding
        text and colors stay stable for stable reading."""
        try:
            self._pulse_phase = not getattr(self, "_pulse_phase", True)
            for mac, dev in list(self.devices.items()):
                if dev.connected:
                    try: self._refresh_board_card(mac)
                    except Exception: pass
        except Exception: pass
        try: self.root.after(600, self._pulse_status_badges)
        except Exception: pass

    def _update_counters(self):
        """v3.12.3: 1-Hz refresh of "BROADCAST - last seen Ns ago" lines.

        Walks every DS-card widget that has a `last_seen_ts` cached and
        rewrites its label.  Cheap: just text update, no relayout."""
        try:
            now = time.time()
            ds = self.settings.get("deep_sleep_assignments", {}) or {}
            for mac, refs in list(self._ds_card_widgets.items()):
                info = ds.get(mac)
                lbl = refs.get("bcast_lbl")
                if not info or lbl is None:
                    continue
                ls = info.get("last_seen_ts") or 0
                if not ls:
                    continue
                delta = max(0, int(now - ls))
                # Format counter as "Ns" / "Nm Ss" / "h:mm:ss".
                if delta < 60:
                    age = f"{delta}s ago"
                elif delta < 3600:
                    age = f"{delta // 60}m {delta % 60}s ago"
                else:
                    age = f"{delta // 3600}h {(delta % 3600) // 60}m ago"
                fresh = delta < 30  # treated as actively broadcasting
                txt = (("[BROADCAST] last seen " + age) if fresh
                       else ("[STALE BROADCAST] last seen " + age))
                fg = T["amber"] if fresh else T["sub"]
                try: lbl.configure(text=txt, fg=fg)
                except Exception: pass
        except Exception: pass
        # Reschedule.
        try:
            self.root.after(1000, self._update_counters)
        except Exception: pass

    def log(self, msg, level="info"):
        """v3.13.7: route log line to Program or Broadcast tab based on
        message prefix. Broadcast-related lines are tinted green by
        default (they represent successful data reception)."""
        ts = datetime.now().strftime("%H:%M:%S")
        is_bcast = (msg.startswith("[BROADCAST]") or
                    msg.startswith("[ADV]") or
                    msg.startswith("[BCAST"))
        # Pick tag — broadcast lines are always "ok" (green) since
        # receiving a broadcast IS a success event.
        if is_bcast:
            tag = "bcast"
        else:
            tag = {"warn": "warn", "ok": "ok", "err": "err"}.get(level, "")
        # Pick destination text widget.
        target_key = "broadcast" if is_bcast else "program"
        try:
            widgets = getattr(self, "_log_widgets", None)
            if widgets and target_key in widgets:
                txt = widgets[target_key][1]
            else:
                txt = self.terminal   # fallback before _build_left_panel
            txt.insert("end", f"[{ts}] {msg}\n", tag)
            lines = int(txt.index("end-1c").split(".")[0])
            if lines > 500:
                txt.delete("1.0", f"{lines - 500}.0")
            txt.see("end")
        except Exception: pass

    def copy_log(self):
        """v3.13.7: copy whichever log tab is currently active to the
        clipboard. The user can switch tabs first to choose what to copy."""
        try:
            key = getattr(self, "_log_active_tab", "program")
            widgets = getattr(self, "_log_widgets", None)
            if widgets and key in widgets:
                content = widgets[key][1].get("1.0", "end-1c")
            else:
                content = self.terminal.get("1.0", "end-1c")
            self.root.clipboard_clear(); self.root.clipboard_append(content)
            tab_name = "Program" if key == "program" else "Broadcast"
            self.log(f"{tab_name} log copied to clipboard")
        except Exception: pass

    def _switch_log_tab(self, key):
        """v3.13.7: show the chosen log tab, hide the other. Updates the
        tab-button highlight and re-applies hidden state from settings
        (show_program_log / show_broadcast_log)."""
        if not hasattr(self, "_log_widgets"): return
        self._log_active_tab = key
        # Visibility filter from settings.
        s = self.settings
        show_prog = s.get("show_program_log", True)
        show_bc   = s.get("show_broadcast_log", True)
        # If active tab is hidden by setting, fall back to the other one.
        if key == "program" and not show_prog:
            key = "broadcast"; self._log_active_tab = key
        if key == "broadcast" and not show_bc:
            key = "program"; self._log_active_tab = key
        # Pack only the chosen widget.
        for k, (wrap, _txt) in self._log_widgets.items():
            try: wrap.pack_forget()
            except Exception: pass
        try:
            self._log_widgets[key][0].pack(fill="both", expand=True)
        except Exception: pass
        # Update tab-button styling.
        for k, b in getattr(self, "_log_tab_btns", {}).items():
            visible = (k == "program" and show_prog) or \
                      (k == "broadcast" and show_bc)
            try:
                if not visible:
                    b.pack_forget()
                else:
                    b.pack(side="left", padx=(0, 2))
                    if k == key:
                        b.configure(bg=T["accentd"], fg=T["accent"])
                    else:
                        b.configure(bg=T["card2"], fg=T["sub"])
            except Exception: pass

    def reset_macos_ble(self):
        if not IS_MAC:
            self.toast.show("BLE reset is only available on macOS", "warn"); return
        if not messagebox.askyesno(
            "Reset macOS Bluetooth?",
            "This restarts the macOS Bluetooth daemon.\nContinue?"):
            return
        import subprocess
        try:
            script = 'do shell script "killall bluetoothd" with administrator privileges'
            subprocess.Popen(["osascript", "-e", script])
            self.log("BLE reset triggered", "warn")
        except Exception as e:
            self.log(f"BLE reset failed: {e}", "err")

    def _beep(self):
        try:
            if IS_WIN:
                import winsound, threading
                def _pat():
                    for freq in (2000, 1500, 2000):
                        try: winsound.Beep(freq, 250)
                        except Exception: pass
                threading.Thread(target=_pat, daemon=True).start()
            elif IS_MAC:
                os.system(
                    "(afplay /System/Library/Sounds/Sosumi.aiff && "
                    " afplay /System/Library/Sounds/Sosumi.aiff && "
                    " afplay /System/Library/Sounds/Sosumi.aiff) &")
            else:
                os.system("paplay /usr/share/sounds/freedesktop/stereo/dialog-warning.oga &")
        except Exception: pass

    def _native_notify(self, title, message):
        try:
            if IS_MAC:
                safe_title = title.replace('"', "'").replace("\\", "")
                safe_msg   = message.replace('"', "'").replace("\\", "")
                cmd = (f'osascript -e \'display notification "{safe_msg}" '
                       f'with title "{safe_title}" sound name "Glass"\' &')
                os.system(cmd)
            elif IS_WIN:
                import threading, subprocess
                def _toast():
                    try:
                        ps_script = (
                            f'[Windows.UI.Notifications.ToastNotificationManager,'
                            f'Windows.UI.Notifications,ContentType=WindowsRuntime] | Out-Null;'
                            f'$template = [Windows.UI.Notifications.ToastNotificationManager]'
                            f'::GetTemplateContent('
                            f'[Windows.UI.Notifications.ToastTemplateType]::ToastText02);'
                            f'$xml = [xml] $template.GetXml();'
                            f'$xml.GetElementsByTagName("text")[0].InnerText = "{title}";'
                            f'$xml.GetElementsByTagName("text")[1].InnerText = "{message}";'
                            f'$template.LoadXml($xml.OuterXml);'
                            f'[Windows.UI.Notifications.ToastNotificationManager]'
                            f'::CreateToastNotifier("ESP32 Monitor").Show($template);'
                        )
                        subprocess.Popen(["powershell", "-NoProfile", "-Command", ps_script],
                                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                         creationflags=0x08000000)
                    except Exception: pass
                threading.Thread(target=_toast, daemon=True).start()
        except Exception: pass

    def _timeout_tick(self):
        # v3.16.3: when no data for >60s the connection is effectively dead
        # — clear stale T/H/S values to "--" so the user doesn't see ghost
        # readings from an hour ago presented as "live".
        STALE_THRESHOLD = 60   # seconds
        for mac, dev in list(self.devices.items()):
            if dev.connected and dev.last_data:
                elapsed = (datetime.now() - dev.last_data).total_seconds()
                ll = getattr(dev, "_last_lbl", None)
                if ll:
                    try:
                        if elapsed < 10:
                            ll.configure(text="data just now", fg=T["accent"])
                        elif elapsed < 60:
                            ll.configure(text=f"data {int(elapsed)}s ago", fg=T["sub2"])
                        elif elapsed < 3600:
                            ll.configure(text=f"data {int(elapsed//60)}m ago", fg=T["amber"])
                        else:
                            ll.configure(text=f"data {int(elapsed//3600)}h ago", fg=T["red"])
                    except Exception: pass
                # Stale guard: if no broadcast/notify for >60s, replace numeric
                # T/H/S with dashes on every visible label so the UI stops
                # lying about live values.
                if elapsed > STALE_THRESHOLD:
                    for attr in ("_temp_lbl", "_hum_lbl", "_soil_lbl",
                                 "_all_temp", "_all_hum", "_all_soil",
                                 "_board_temp", "_board_hum", "_board_soil"):
                        lbl = getattr(dev, attr, None)
                        if lbl:
                            try:
                                cur = lbl.cget("text")
                                if cur != "--":
                                    lbl.configure(text="--", fg=T["sub"])
                            except Exception: pass
            # v3.16.24: refresh the battery indicator per device.
            self._refresh_battery_indicator(dev)
        # v3.16.25: every minute, check if any broadcast-only device
        # has gone silent for too long — auto-restart the BLE scanner.
        try:
            now_t = time.time()
            if now_t - getattr(self, "_last_bcast_health_check", 0) > 60:
                self._last_bcast_health_check = now_t
                self._check_broadcast_health()
        except Exception: pass
        self.root.after(5000, self._timeout_tick)

    def _check_broadcast_health(self):
        """v3.16.25: auto-recovery.  If a Deep-Sleep / broadcast-only
        plate has been silent for more than 2× its expected interval
        (plus 30 s grace), restart the BLE scanner — macOS often
        stops surfacing advertisements after long quiet periods even
        though the plate is still broadcasting normally.  Without
        this, the user had to manually restart the whole app every
        time the scanner went idle."""
        try:
            now = time.time()
            for mac, dev in list(self.devices.items()):
                if not getattr(dev, "broadcast_only", False):
                    continue
                last = getattr(dev, "_last_bcast_ts", None)
                if last is None:
                    continue
                # Expected interval in seconds — fall back to 5 min.
                iv_s = float(dev.remote_interval or 300)
                # 2× interval + 30 s grace, minimum 3 min total.
                timeout_s = max(180.0, iv_s * 2.0 + 30.0)
                elapsed = now - last
                if elapsed <= timeout_s:
                    continue
                # Rate-limit: don't reset more than once every 5 min.
                last_reset = getattr(self, "_last_auto_scanner_reset", 0)
                if now - last_reset < 300:
                    return
                self._last_auto_scanner_reset = now
                self.log(
                    f"[AUTO-RECOVER] {dev.label} silent {int(elapsed)}s "
                    f"(interval={int(iv_s)}s) — restarting BLE scanner",
                    "warn")
                try: self.toast.show("BLE scanner auto-restarted", "warn")
                except Exception: pass
                # Soft-restart the scanner: flip scan_active off and
                # back on; the running _scan_loop will exit cleanly
                # and a fresh one will start.
                try:
                    was_active = self.scan_active
                    self.scan_active = False
                    if was_active:
                        self.root.after(2500,
                                        lambda: self.start_scan())
                except Exception as _e:
                    try: self.log(f"[AUTO-RECOVER] restart err: {_e}", "err")
                    except Exception: pass
                return  # only one reset per check
        except Exception as e:
            try: self.log(f"[AUTO-RECOVER] check err: {e}", "err")
            except Exception: pass

    # v3.16.24: redraw the small phone-style battery bar based on
    # how much time has elapsed since recording started vs. the
    # configured runtime estimate.  Cleared (hidden) when the device
    # isn't recording so the user isn't shown a stale percentage.
    def _refresh_battery_indicator(self, dev):
        canvas    = getattr(dev, "_bat_canvas",   None)
        pct_lbl   = getattr(dev, "_bat_pct_lbl",  None)
        left_lbl  = getattr(dev, "_bat_left_lbl", None)
        if canvas is None or pct_lbl is None or left_lbl is None:
            return
        try:
            # Hide if user turned off battery mode, not recording, or
            # no estimate stored.
            bat_on  = bool(self.settings.get("battery_enabled", True))
            est_h   = float(self.settings.get("battery_runtime_h", 0) or 0)
            started_at = getattr(dev, "_recording_started_at", None)
            if (not bat_on) or (not dev.is_logging) or est_h <= 0 \
                    or started_at is None:
                canvas.delete("all")
                pct_lbl.configure(text="")
                left_lbl.configure(text="")
                return
            # Compute elapsed and remaining.
            elapsed_h = max(0.0,
                            (datetime.now() - started_at).total_seconds() / 3600.0)
            pct = max(0.0, min(1.0, 1.0 - (elapsed_h / est_h)))
            remaining_h = max(0.0, est_h - elapsed_h)

            # Colour by zone.
            if   pct > 0.50: col = T.get("accent", "#22c55e")  # green
            elif pct > 0.20: col = T.get("amber",  "#f59e0b")  # yellow
            else:            col = T.get("red",    "#dc2626")  # red

            # Redraw phone-style battery icon.
            canvas.delete("all")
            W, H = 42, 14
            body_w = W - 4   # leave room for the tip
            # Outline
            canvas.create_rectangle(1, 2, body_w, H - 2,
                                    outline=T.get("sub", "#888"),
                                    width=1)
            # Tip
            canvas.create_rectangle(body_w, 5, W - 1, H - 5,
                                    fill=T.get("sub", "#888"), outline="")
            # Fill
            fill_w = int((body_w - 4) * pct)
            if fill_w > 0:
                canvas.create_rectangle(3, 4, 3 + fill_w, H - 4,
                                        fill=col, outline="")
            pct_lbl.configure(text=f"{int(pct * 100)}%", fg=col)
            left_lbl.configure(text=format_runtime_h(remaining_h) + " left",
                               fg=T.get("sub", "#888"))
        except Exception:
            pass

    def _poll_window(self):
        try:
            state = self.root.wm_state()
            if state in ("iconic", "withdrawn"):
                self._was_withdrawn = True
            elif self._was_withdrawn:
                self._was_withdrawn = False
                self.root.deiconify(); self.root.lift()
                self.root.attributes("-topmost", True)
                self.root.after(100, lambda: self.root.attributes("-topmost", False))
                self.root.focus_force()
        except Exception: pass
        self.root.after(200, self._poll_window)

    def _on_close(self):
        self.scan_active = False
        for mac in list(self.devices.keys()):
            asyncio.run_coroutine_threadsafe(self._disconnect(mac), self.loop)
        self.root.after(400, self.root.destroy)

    def _restart_app(self):
        import sys
        self.scan_active = False
        for mac in list(self.devices.keys()):
            try:
                asyncio.run_coroutine_threadsafe(self._disconnect(mac), self.loop)
            except Exception: pass
        def _do_restart():
            try: self.root.destroy()
            except Exception: pass
            os.execv(sys.executable, [sys.executable] + sys.argv)
        self.root.after(500, _do_restart)


# ===============================================================
#  GLOBAL FILE MANAGER
# ===============================================================
class GlobalFileManager:
    """v3.16.29: full redesign.
       - fast scan (no per-file CSV open; device key derived from filename)
       - bigger / cleaner UI (larger fonts, padded rows, real checkboxes)
       - search box, Select All / Clear All
       - 4 merge variants: Concatenate, Wide pivot, Hourly aggregate, SQLite
    """

    # Filename pattern  <DEVICE>_<YYYYMMDD>_<HHMMSS>.csv  →  device = group 1
    _FNAME_RE = re.compile(r"^(.+)_(\d{8})_(\d{6})\.csv$")

    def __init__(self, app):
        self.app = app
        self._selected = {}     # path -> bool
        self._groups   = {}     # key -> [records]
        self._active_key = "__ALL__"
        self._search   = ""
        self._build()

    # ── filename-based device detection (FAST — no CSV open) ──
    @classmethod
    def _device_from_filename(cls, fname):
        m = cls._FNAME_RE.match(fname)
        if not m: return "Unknown"
        raw = m.group(1).strip()
        # Restore the original device label heuristically: leading
        # plate-id token + optional " (suffix)" → "S (DEVKIT)" form.
        if "_(" in raw and raw.endswith(")"):
            head, tail = raw.split("_(", 1)
            return f"{head} ({tail}"
        return raw

    def _scan_files(self):
        groups = {"__ALL__": []}
        seen = set()
        scan_dirs = [self.app.log_dir, self.app.separately_dir]
        try:
            od = (self.app.settings.get("onedrive_folder") or "").strip()
            if od and os.path.isdir(od):
                scan_dirs.append(od)
                od_log = os.path.join(od, "LOG")
                if os.path.isdir(od_log): scan_dirs.append(od_log)
        except Exception: pass
        for d in scan_dirs:
            if not d or not os.path.isdir(d): continue
            try: entries = os.listdir(d)
            except Exception: continue
            for fname in entries:
                if not fname.lower().endswith(".csv"): continue
                fp = os.path.join(d, fname)
                if fp in seen: continue
                seen.add(fp)
                try: mt = os.path.getmtime(fp); sz = os.path.getsize(fp)
                except Exception: mt = sz = 0
                key = self._device_from_filename(fname)
                rec = (fp, fname, mt, sz, key)
                groups["__ALL__"].append(rec)
                groups.setdefault(key, []).append(rec)
        for k in groups: groups[k].sort(key=lambda r: r[2], reverse=True)
        return groups

    # ── UI construction ──
    def _build(self):
        pop = tk.Toplevel(self.app.root); self.pop = pop
        pop.title("All Data"); pop.configure(bg=T["bg"])
        pop.grab_set(); pop.resizable(True, True)
        center_popup(pop, 1180, 720, self.app.root)
        pop.minsize(960, 560)

        # ── header ──
        hdr = tk.Frame(pop, bg=T["panel"]); hdr.pack(fill="x")
        tk.Label(hdr, text="  All Data", bg=T["panel"], fg=T["text"],
                 font=(FONT_FAMILY, 16, "bold"), pady=14).pack(side="left")
        mkbtn(hdr, "Refresh", self._refresh, style="ghost",
              pady=8, padx=18).pack(side="right", padx=10)
        # search box
        search_wrap = tk.Frame(hdr, bg=T["panel"])
        search_wrap.pack(side="right", padx=10)
        tk.Label(search_wrap, text="Search:",
                 bg=T["panel"], fg=T["sub2"],
                 font=(FONT_FAMILY, 10)).pack(side="left", padx=(0, 6))
        self._search_var = tk.StringVar()
        ent = tk.Entry(search_wrap, textvariable=self._search_var,
                       font=(FONT_FAMILY, 11), bg=T["card"], fg=T["text"],
                       insertbackground=T["text"], relief="flat", width=24,
                       highlightthickness=1,
                       highlightbackground=T["border"],
                       highlightcolor=T["accent"], bd=0)
        ent.pack(side="left", ipady=5)
        self._search_var.trace_add(
            "write", lambda *_: (setattr(self, "_search",
                                          self._search_var.get().lower()),
                                  self._draw_list()))

        body = tk.Frame(pop, bg=T["bg"]); body.pack(fill="both", expand=True,
                                                    padx=12, pady=10)

        # ── tab row (device groups) ──
        self._tab_row = tk.Frame(body, bg=T["panel"])
        self._tab_row.pack(fill="x", pady=(0, 8))

        # ── main split: list on left, actions on right ──
        main = tk.Frame(body, bg=T["bg"]); main.pack(fill="both", expand=True)
        self._list_frame = tk.Frame(main, bg=T["panel"])
        self._list_frame.pack(side="left", fill="both", expand=True,
                              padx=(0, 8))
        right = tk.Frame(main, bg=T["panel"], width=280)
        right.pack(side="left", fill="y"); right.pack_propagate(False)

        # ── right-side action panel ──
        tk.Label(right, text="SELECTION", bg=T["panel"], fg=T["accent"],
                 font=(FONT_FAMILY, 9, "bold")
                 ).pack(anchor="w", padx=14, pady=(16, 4))
        self._sel_lbl = tk.Label(right, text="No files selected",
                                 bg=T["panel"], fg=T["sub"],
                                 font=(FONT_FAMILY, 10))
        self._sel_lbl.pack(anchor="w", padx=14, pady=(0, 6))
        sel_btns = tk.Frame(right, bg=T["panel"])
        sel_btns.pack(fill="x", padx=14, pady=(0, 8))
        mkbtn(sel_btns, "Select all",
              self._select_all, style="ghost", pady=4, padx=6
              ).pack(side="left", expand=True, fill="x", padx=(0, 4))
        mkbtn(sel_btns, "Clear",
              self._clear_selection, style="ghost", pady=4, padx=6
              ).pack(side="left", expand=True, fill="x")

        tk.Label(right, text="MERGE & EXPORT", bg=T["panel"], fg=T["accent"],
                 font=(FONT_FAMILY, 9, "bold")
                 ).pack(anchor="w", padx=14, pady=(12, 4))
        # Four merge variants:
        mkbtn(right, "Merge → single CSV (time-sorted)",
              self._merge_concat, style="success",
              pady=8, padx=10
              ).pack(fill="x", padx=14, pady=3)
        mkbtn(right, "Merge → wide table (one row per time)",
              self._merge_wide, style="blue",
              pady=8, padx=10
              ).pack(fill="x", padx=14, pady=3)
        mkbtn(right, "Merge → hourly averages",
              self._merge_hourly, style="blue",
              pady=8, padx=10
              ).pack(fill="x", padx=14, pady=3)
        mkbtn(right, "Export → SQLite database (.db)",
              self._export_sqlite, style="primary",
              pady=8, padx=10
              ).pack(fill="x", padx=14, pady=3)

        tk.Label(right, text="FILE OPERATIONS",
                 bg=T["panel"], fg=T["accent"],
                 font=(FONT_FAMILY, 9, "bold")
                 ).pack(anchor="w", padx=14, pady=(16, 4))
        mkbtn(right, "Export selected as ZIP",
              self._zip, style="ghost", pady=6, padx=10
              ).pack(fill="x", padx=14, pady=3)
        mkbtn(right, "Delete selected",
              self._delete, style="danger", pady=6, padx=10
              ).pack(fill="x", padx=14, pady=3)

        tk.Frame(right, bg=T["panel"]).pack(fill="y", expand=True)
        mkbtn(right, "Close",
              self.pop.destroy, style="ghost", pady=8
              ).pack(fill="x", padx=14, pady=14)

        # Initial load — show "loading" placeholder, then scan async
        tk.Label(self._list_frame, text="Loading file list…",
                 bg=T["panel"], fg=T["sub"],
                 font=(FONT_FAMILY, 11)).pack(pady=30)
        self.pop.after(50, self._refresh)

    def _refresh(self):
        self._groups = self._scan_files()
        self._active_key = "__ALL__"
        self._selected = {}
        for w in self._tab_row.winfo_children(): w.destroy()
        for k in ["__ALL__"] + sorted(
                [g for g in self._groups.keys() if g != "__ALL__"]):
            label = "All" if k == "__ALL__" else k
            cnt = len(self._groups[k])
            b = tk.Label(self._tab_row, text=f"{label} ({cnt})",
                         bg=T["card2"] if k == self._active_key else T["panel"],
                         fg=T["text"] if k == self._active_key else T["sub"],
                         font=(FONT_FAMILY, 11, "bold"),
                         padx=14, pady=8, cursor="hand2")
            b.pack(side="left", padx=3)
            b.bind("<Button-1>", lambda e, key=k: self._switch(key))
        self._draw_list()
        self._update_sel()

    def _switch(self, key):
        self._active_key = key
        for child in self._tab_row.winfo_children():
            try:
                t = child.cget("text")
                lbl = "All" if key == "__ALL__" else key
                if t.startswith(f"{lbl} ("):
                    child.configure(bg=T["card2"], fg=T["text"])
                else:
                    child.configure(bg=T["panel"], fg=T["sub"])
            except Exception: pass
        self._draw_list()

    def _draw_list(self):
        for w in self._list_frame.winfo_children(): w.destroy()
        # column headers
        head = tk.Frame(self._list_frame, bg=T["panel"])
        head.pack(fill="x", padx=10, pady=(8, 0))
        tk.Label(head, text="", bg=T["panel"], width=4
                 ).pack(side="left")
        tk.Label(head, text="FILE NAME", bg=T["panel"], fg=T["sub2"],
                 font=(FONT_FAMILY, 8, "bold"), anchor="w"
                 ).pack(side="left", fill="x", expand=True, padx=4)
        tk.Label(head, text="MODIFIED", bg=T["panel"], fg=T["sub2"],
                 font=(FONT_FAMILY, 8, "bold"), width=18, anchor="w"
                 ).pack(side="right", padx=8)
        tk.Label(head, text="SIZE", bg=T["panel"], fg=T["sub2"],
                 font=(FONT_FAMILY, 8, "bold"), width=10, anchor="e"
                 ).pack(side="right", padx=8)
        tk.Label(head, text="DEVICE", bg=T["panel"], fg=T["sub2"],
                 font=(FONT_FAMILY, 8, "bold"), width=14, anchor="w"
                 ).pack(side="right", padx=8)

        # scrollable list area
        list_outer = tk.Frame(self._list_frame, bg=T["logbg"])
        list_outer.pack(fill="both", expand=True, padx=8, pady=(4, 8))
        canvas = tk.Canvas(list_outer, bg=T["logbg"], highlightthickness=0)
        sb = ttk.Scrollbar(list_outer, orient="vertical",
                           command=canvas.yview)
        canvas.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        canvas.pack(side="left", fill="both", expand=True)
        inner = tk.Frame(canvas, bg=T["logbg"])
        win_id = canvas.create_window((0, 0), window=inner, anchor="nw")
        inner.bind("<Configure>",
                   lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.bind("<Configure>",
                    lambda e: canvas.itemconfig(win_id, width=e.width))
        if IS_MAC:
            canvas.bind("<MouseWheel>",
                lambda e: canvas.yview_scroll(-1 if e.delta > 0 else 1,
                                              "units"))
        else:
            canvas.bind("<MouseWheel>",
                lambda e: canvas.yview_scroll(
                    int(-1 * (e.delta / 120)), "units"))

        files = self._groups.get(self._active_key, [])
        if self._search:
            files = [r for r in files
                     if self._search in r[1].lower()
                     or self._search in r[4].lower()]

        if not files:
            tk.Label(inner, text="No files match.",
                     bg=T["logbg"], fg=T["sub"],
                     font=(FONT_FAMILY, 11), pady=30).pack(fill="x")
            return

        # Use a real ttk.Checkbutton for each row for proper macOS look.
        style = ttk.Style()
        try:
            style.configure("Big.TCheckbutton",
                            background=T["card"], foreground=T["text"],
                            font=(FONT_FAMILY, 11))
        except Exception: pass

        self._row_vars = {}
        for idx, (fp, fname, mt, sz, key) in enumerate(files):
            row_bg = T["card2"] if idx % 2 == 0 else T["card"]
            row = tk.Frame(inner, bg=row_bg)
            row.pack(fill="x", pady=1)
            var = tk.BooleanVar(value=self._selected.get(fp, False))
            self._row_vars[fp] = var
            chk = tk.Checkbutton(row, variable=var,
                                 bg=row_bg, activebackground=row_bg,
                                 selectcolor=T.get("card", "#ffffff"),
                                 fg=T["accent"], cursor="hand2",
                                 command=lambda f=fp, v=var:
                                     self._toggle_row(f, v))
            chk.pack(side="left", padx=(8, 4), pady=6)
            tk.Label(row, text=fname, bg=row_bg, fg=T["text"],
                     font=(FONT_MONO_FAMILY, 11), anchor="w", padx=4
                     ).pack(side="left", fill="x", expand=True, pady=6)
            mt_str = (datetime.fromtimestamp(mt).strftime("%Y-%m-%d %H:%M")
                      if mt else "—")
            tk.Label(row, text=mt_str, bg=row_bg, fg=T["sub"],
                     font=(FONT_FAMILY, 10), width=18, anchor="w"
                     ).pack(side="right", padx=8, pady=6)
            tk.Label(row, text=(f"{sz/1024:.1f} KB" if sz else "—"),
                     bg=row_bg, fg=T["sub"],
                     font=(FONT_FAMILY, 10), width=10, anchor="e"
                     ).pack(side="right", padx=8, pady=6)
            tk.Label(row, text=(key if self._active_key == "__ALL__" else ""),
                     bg=row_bg, fg=T["sub2"],
                     font=(FONT_FAMILY, 10, "bold"), width=14, anchor="w"
                     ).pack(side="right", padx=8, pady=6)

    def _toggle_row(self, fp, var):
        self._selected[fp] = bool(var.get())
        self._update_sel()

    def _select_all(self):
        files = self._groups.get(self._active_key, [])
        if self._search:
            files = [r for r in files
                     if self._search in r[1].lower()
                     or self._search in r[4].lower()]
        for fp, *_ in files:
            self._selected[fp] = True
            v = self._row_vars.get(fp)
            if v: v.set(True)
        self._update_sel()

    def _clear_selection(self):
        for fp in list(self._selected.keys()):
            self._selected[fp] = False
            v = self._row_vars.get(fp)
            if v: v.set(False)
        self._update_sel()

    def _update_sel(self):
        n = sum(1 for v in self._selected.values() if v)
        try:
            self._sel_lbl.configure(
                text=(f"{n} file(s) selected" if n
                      else "No files selected"),
                fg=T["accent"] if n else T["sub"])
        except Exception: pass

    def _selected_paths(self):
        return [fp for fp, v in self._selected.items() if v]

    # ── helpers: parse one CSV file → list of dict rows ──
    @staticmethod
    def _parse_csv(fp):
        """Return list of dicts {dt, t, h, s, device, source}.
        Skips header. Tolerant of stray junk lines."""
        rows = []
        src = os.path.basename(fp)
        try:
            with open(fp, "r", encoding="utf-8-sig", errors="ignore") as f:
                rdr = csv.reader(f, delimiter=";")
                first = True
                for r in rdr:
                    if not r or len(r) < 4: continue
                    if first and r[0].lower().startswith("datetime"):
                        first = False; continue
                    first = False
                    dt_raw = r[0].strip()
                    dt = None
                    for fmt in ("%d.%m.%Y %H:%M:%S", "%Y-%m-%d %H:%M:%S",
                                "%d.%m.%Y %H:%M",    "%Y-%m-%d %H:%M"):
                        try: dt = datetime.strptime(dt_raw, fmt); break
                        except Exception: continue
                    if dt is None: continue
                    def _to_f(x):
                        try: return float(x.replace(",", "."))
                        except Exception: return None
                    t = _to_f(r[1])
                    h = _to_f(r[2]) if len(r) >= 3 else None
                    s = _to_f(r[3]) if len(r) >= 4 else None
                    dev = (r[4].strip() if len(r) >= 5 else "") or "?"
                    rows.append({"dt": dt, "t": t, "h": h, "s": s,
                                 "device": dev, "source": src})
        except Exception:
            pass
        return rows

    # ── merge variants ──
    def _ask_output(self, ext, default_name):
        return filedialog.asksaveasfilename(
            defaultextension=ext,
            filetypes=[(ext.upper().lstrip("."), f"*{ext}"), ("All", "*.*")],
            initialfile=default_name,
            parent=self.pop)

    def _merge_concat(self):
        ps = self._selected_paths()
        if not ps:
            messagebox.showinfo("No selection", "Select files first."); return
        out = self._ask_output(
            ".csv",
            f"merged_{datetime.now().strftime('%Y%m%d_%H%M%S')}.csv")
        if not out: return
        all_rows = []
        for fp in ps: all_rows.extend(self._parse_csv(fp))
        all_rows.sort(key=lambda r: r["dt"])
        try:
            with open(out, "w", newline="", encoding="utf-8-sig") as f:
                w = csv.writer(f, delimiter=";")
                w.writerow(["DateTime", "Temp", "Air Humidity",
                            "Soil Humidity", "Device", "Source"])
                for r in all_rows:
                    w.writerow([
                        r["dt"].strftime("%Y-%m-%d %H:%M:%S"),
                        f"{r['t']:.2f}" if r["t"] is not None else "",
                        f"{r['h']:.2f}" if r["h"] is not None else "",
                        f"{r['s']:.2f}" if r["s"] is not None else "",
                        r["device"], r["source"]])
            self.app.toast.show(
                f"Merged {len(ps)} files → {len(all_rows)} rows", "ok")
            self.app.log(f"[MERGE] {len(all_rows)} rows → {out}", "ok")
        except Exception as e:
            messagebox.showerror("Merge error", str(e))

    def _merge_wide(self):
        ps = self._selected_paths()
        if not ps:
            messagebox.showinfo("No selection", "Select files first."); return
        out = self._ask_output(
            ".csv",
            f"merged_wide_{datetime.now().strftime('%Y%m%d_%H%M%S')}.csv")
        if not out: return
        # Group rows by device, then by timestamp (rounded to second).
        by_dev_ts = {}
        devices = []
        for fp in ps:
            for r in self._parse_csv(fp):
                dev = r["device"] or "?"
                if dev not in by_dev_ts:
                    by_dev_ts[dev] = {}
                    devices.append(dev)
                ts = r["dt"].strftime("%Y-%m-%d %H:%M:%S")
                by_dev_ts[dev][ts] = r
        devices = sorted(set(devices))
        # Union of all timestamps.
        all_ts = sorted({ts for d in by_dev_ts.values() for ts in d.keys()})
        try:
            with open(out, "w", newline="", encoding="utf-8-sig") as f:
                w = csv.writer(f, delimiter=";")
                header = ["DateTime"]
                for d in devices:
                    header += [f"T_{d}", f"H_{d}", f"S_{d}"]
                w.writerow(header)
                for ts in all_ts:
                    row = [ts]
                    for d in devices:
                        r = by_dev_ts.get(d, {}).get(ts)
                        if r:
                            row += [
                                f"{r['t']:.2f}" if r["t"] is not None else "",
                                f"{r['h']:.2f}" if r["h"] is not None else "",
                                f"{r['s']:.2f}" if r["s"] is not None else ""]
                        else:
                            row += ["", "", ""]
                    w.writerow(row)
            self.app.toast.show(
                f"Wide merge: {len(all_ts)} rows × {len(devices)} dev", "ok")
            self.app.log(
                f"[MERGE-WIDE] {len(all_ts)} rows, {len(devices)} dev → {out}",
                "ok")
        except Exception as e:
            messagebox.showerror("Wide merge error", str(e))

    def _merge_hourly(self):
        ps = self._selected_paths()
        if not ps:
            messagebox.showinfo("No selection", "Select files first."); return
        out = self._ask_output(
            ".csv",
            f"merged_hourly_{datetime.now().strftime('%Y%m%d_%H%M%S')}.csv")
        if not out: return
        buckets = {}   # (hour_key, device) -> {t:[], h:[], s:[]}
        for fp in ps:
            for r in self._parse_csv(fp):
                hk = r["dt"].strftime("%Y-%m-%d %H:00")
                k = (hk, r["device"] or "?")
                b = buckets.setdefault(k,
                    {"t": [], "h": [], "s": [], "n": 0})
                if r["t"] is not None: b["t"].append(r["t"])
                if r["h"] is not None: b["h"].append(r["h"])
                if r["s"] is not None: b["s"].append(r["s"])
                b["n"] += 1
        keys = sorted(buckets.keys(), key=lambda x: (x[0], x[1]))
        try:
            with open(out, "w", newline="", encoding="utf-8-sig") as f:
                w = csv.writer(f, delimiter=";")
                w.writerow(["Hour", "Device", "Samples",
                            "Avg_Temp", "Avg_AirH", "Avg_Soil"])
                for hk, dev in keys:
                    b = buckets[(hk, dev)]
                    def _avg(xs): return (sum(xs)/len(xs)) if xs else None
                    a_t, a_h, a_s = _avg(b["t"]), _avg(b["h"]), _avg(b["s"])
                    w.writerow([
                        hk, dev, b["n"],
                        f"{a_t:.2f}" if a_t is not None else "",
                        f"{a_h:.2f}" if a_h is not None else "",
                        f"{a_s:.2f}" if a_s is not None else ""])
            self.app.toast.show(
                f"Hourly merge: {len(keys)} buckets", "ok")
            self.app.log(
                f"[MERGE-HOUR] {len(keys)} buckets → {out}", "ok")
        except Exception as e:
            messagebox.showerror("Hourly merge error", str(e))

    def _export_sqlite(self):
        ps = self._selected_paths()
        if not ps:
            messagebox.showinfo("No selection", "Select files first."); return
        out = self._ask_output(
            ".db",
            f"esp32_data_{datetime.now().strftime('%Y%m%d_%H%M%S')}.db")
        if not out: return
        try:
            import sqlite3
        except Exception as e:
            messagebox.showerror("SQLite", f"sqlite3 not available: {e}")
            return
        try:
            if os.path.exists(out): os.remove(out)
            conn = sqlite3.connect(out)
            cur = conn.cursor()
            cur.execute("""
                CREATE TABLE measurements (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    datetime TEXT NOT NULL,
                    epoch    INTEGER NOT NULL,
                    temp     REAL,
                    humidity REAL,
                    soil     REAL,
                    device   TEXT,
                    source   TEXT
                )""")
            cur.execute("CREATE INDEX idx_dt ON measurements(epoch)")
            cur.execute("CREATE INDEX idx_dev ON measurements(device)")
            total = 0
            for fp in ps:
                rows = self._parse_csv(fp)
                cur.executemany("""
                    INSERT INTO measurements
                        (datetime, epoch, temp, humidity, soil, device, source)
                    VALUES (?, ?, ?, ?, ?, ?, ?)""",
                    [(r["dt"].strftime("%Y-%m-%d %H:%M:%S"),
                      int(r["dt"].timestamp()),
                      r["t"], r["h"], r["s"], r["device"], r["source"])
                     for r in rows])
                total += len(rows)
            conn.commit(); conn.close()
            self.app.toast.show(
                f"SQLite export: {total} rows", "ok")
            self.app.log(
                f"[SQLITE] {len(ps)} files → {total} rows → {out}", "ok")
        except Exception as e:
            messagebox.showerror("SQLite export error", str(e))

    def _zip(self):
        ps = self._selected_paths()
        if not ps:
            messagebox.showinfo("No selection", "Select files first."); return
        path = filedialog.asksaveasfilename(
            defaultextension=".zip", filetypes=[("ZIP", "*.zip")],
            initialfile=f"export_{datetime.now().strftime('%Y%m%d_%H%M%S')}.zip",
            parent=self.pop)
        if not path: return
        try:
            with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
                for fp in ps: z.write(fp, arcname=os.path.basename(fp))
            self.app.toast.show(f"Saved {len(ps)} files", "ok")
        except Exception as e:
            messagebox.showerror("ZIP error", str(e))

    def _delete(self):
        ps = self._selected_paths()
        if not ps:
            messagebox.showinfo("No selection", "Select files first."); return
        if not messagebox.askyesno("Delete?",
                                   f"Delete {len(ps)} file(s) permanently?"):
            return
        for fp in ps:
            try: os.remove(fp)
            except Exception as e:
                self.app.log(f"[ERR] delete {fp}: {e}", "err")
        self._refresh()


# ===============================================================
#  MAIN
# ===============================================================
def main():
    settings = load_settings()
    init_theme(settings.get("theme", "dark"))
    root = tk.Tk()
    # v3.16.31: on Windows query the actual DPI and scale Tk accordingly
    # so widget sizes and fonts render at native resolution.  On 100 % DPI
    # scaling stays 1.0 (default).  On 150 % display this yields 1.5.
    if IS_WIN:
        try:
            from ctypes import windll
            hdc = windll.user32.GetDC(0)
            LOGPIXELSX = 88
            dpi = windll.gdi32.GetDeviceCaps(hdc, LOGPIXELSX)
            windll.user32.ReleaseDC(0, hdc)
            scaling = dpi / 72.0  # Tk uses 72 DPI as base
            root.tk.call("tk", "scaling", scaling)
        except Exception:
            pass
    apply_ttk_styles(root)
    app = ESP32Monitor(root)
    root.mainloop()


if __name__ == "__main__":
    main()
