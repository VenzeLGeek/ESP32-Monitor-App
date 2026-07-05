# ESP32 Monitor — Desktop App

The cross-platform desktop application for my energy-efficient wireless sensor network (B.Sc. thesis, Technical University of Košice, Slovakia, 2026).

Written in **Python** (~9,700 lines), it connects to ESP32 sensor nodes over Bluetooth Low Energy and gives you everything in one place — live readings, graphs, recording and data export — from a single codebase on **Windows and macOS**.

## What it does

- **Live monitoring** of temperature, air humidity and soil moisture from multiple nodes at once.
- **Real-time graphs** and per-node configuration (interval, power mode, thresholds) over BLE — no reflashing.
- **CSV logging** with **cloud sync** (OneDrive, Google Drive, Dropbox, iCloud, Yandex Disk).
- **Merge / export** data to a single CSV, a wide table, hourly averages, a **SQLite** database or a ZIP.
- **Email alerts** when the soil gets too dry.
- Reads the **Broadcast** stream from nodes in Deep Sleep — live data while the board sleeps.

## Tech

`Python` · `bleak` (async BLE) · `tkinter` (GUI) · `matplotlib` (plots) · `asyncio` · packaged with **PyInstaller**

## Run

```bash
python3 esp32_monitor_v3_16_35_II.py   # needs: bleak, matplotlib
```

Pre-built downloads (Windows `.exe` / macOS `.app`) are available on my portfolio. The firmware for the boards lives in a separate repo: **ESP32-Monitor-Firmware**.

## License

© 2026 Yan Kasabutski. All rights reserved — published for portfolio purposes. See `LICENSE.txt`.

**Author:** Yan Kasabutski · yan6050773@gmail.com
