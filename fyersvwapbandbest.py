#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
MAYANK VWAP BAND PULLBACK  |  ATM CE + ATM PE option charts  |  REPLAY + PAPER + LIVE  |  FYERS market data, AutoTrader orders
=======================================================================================================================

Python port of the Pine strategy
  "NIFTY VWAP Band Pullback Reversal - Option Buying (R-multiple) [FIXED SL + PROFIT LOCK TRAIL + CE/PE]".

FYERS supplies all index/option market data and quotes. AutoTrader remains responsible for every live order,
position, order-book and square-off operation. Strategy engine and GUI controls are preserved.

- At the market open the index spot is read and the ATM CALL and ATM PUT are LOCKED for the day.
- The strategy runs separately on the CE option chart and on the PE option chart (daily-anchored VWAP +/- N std-dev bands,
    volume weighted, exactly like ta.vwap in Pine):
        BUY setup   : candle CLOSES above the upper band -> ARMED; price pulls back to VWAP or deeper into the band
                      (down to the lower band; a close below the lower band invalidates the setup);
                      a bullish reversal candle forms in the pullback area -> signal candle;
                      STOP-ENTRY BUY only above that signal candle HIGH (valid for N bars).
        SELL setup  : candle CLOSES below the lower band -> ARMED; price pulls back to VWAP or deeper into the band
                      (up to the upper band; a close above the upper band invalidates the setup);
                      a bearish reversal candle forms in the pullback area -> signal candle;
                      STOP-ENTRY SELL only below that signal candle LOW (valid for N bars).
                      Signal candle HIGH and LOW are included in the signal/replay details.
        Trade direction: Buy Only (default) / Sell Only / Both.
                      "Sell" = naked option selling (needs margin).
        STOP        : FIXED points from the entry trigger (default 20)  - or Band / VWAP / Signal candle if fixed is off
        TARGET      : R multiple x initial risk (default 2R)
        PROFIT LOCK : after +X points the stop trails the best price by Y points (default 50 / 15).  The stop only tightens.
                      Trail basis Close (best close) or Touch (best high / low).  Updated at candle close, like Pine.
        EXIT        : target / stop (Touch = intrabar, Close = candle close, exit at market) / force exit 15:15
- All points are OPTION PREMIUM points (the strategy runs on the option charts).
- PAPER and LIVE.  LIVE orders go through AutoTrader Web -> your broker:
        app-managed STOP-ENTRY (LTP crosses the trigger) -> LIMIT entry (price-capped) -> broker target LIMIT rests ->
        broker-side STOP_LOSS_LIMIT protection for Touch stops (options use SL-L; SL-M is not used) ->
        broker target LIMIT rests -> app-managed trail / Close-basis stop -> force exit.
- Open the app at any time (even after market): the day is replayed from the candles and every setup, entry, trail and
    exit is listed under "Strategy replay".  Trades really placed by this app are listed under "Placed trades" and restored
    after a restart.

FYERS LOGIN: enter App ID, App Secret and Redirect URL, click Open FYERS Login, complete login, paste the returned
auth_code and click Generate / Check FYERS token. FYERS access tokens expire daily at 6:30 AM; complete login again each day.

ORDER SYSTEM: same proven flow as mayank_pro_orb_autotrader.py (price-capped LIMIT entry -> reprice -> capped fallback ->
resting broker target LIMIT -> app-supervised exits -> square-off reconcile), plus a broker-side SL-L stop for Touch stops.
The entry price cap is measured from the LTP that triggered the stop-entry (not from the trigger level).

FIX (this version): FYERS market-data requests are shared through the client. The live poller pauses while an entry thread is working.
- FYERS quote() retries on rate-limit / network errors and raises QuoteError only if every retry fails,
- the live poller pauses while an entry is in progress,
- a quote failure BEFORE any order is sent is NOT an "uncertain entry": the stop-entry stays pending and is retried
    while it is still valid (no alert, no day lock),
- a quote failure AFTER an order was sent never discards fills already booked,
- AutoTrader 429 rate-limit backoff and slower order-book polling reduce HTTP 429 errors.

Install:  pip install requests AutoTrader-Web-API-Stocks-Developer
Run:      python mayank_vwap_band_fyers_autotrader.py                (GUI)
          python mayank_vwap_band_fyers_autotrader.py --headless     (console, uses vwap_config.json)
          python mayank_vwap_band_fyers_autotrader.py --selftest     (offline test with fake data)

IMPORTANT: LIVE stop-entry remains app-managed. For Touch stops, the app places a broker-side STOP_LOSS (SL-L)
order immediately after a confirmed entry fill. The protective stop is submitted through AutoTrader as an SL-L order and can remain unfilled after a fast gap. Close-basis stops and profit-lock trailing remain app-managed.
Keep the app, internet and FYERS market data running for entries, trailing and recovery. Start with PAPER.
"""
from __future__ import annotations

import argparse
import base64
import csv
import hashlib
import hmac
import io
import json
import math
import os
import random
import struct
import sys
import threading
import time
import traceback
import urllib.parse
import webbrowser
import secrets
from datetime import date, datetime, time as dtime, timedelta, timezone

import requests

try:
    import tkinter as tk
    from tkinter import ttk, messagebox, simpledialog
except Exception:
    tk = None

APP_DIR = os.path.dirname(os.path.abspath(__file__))
CONFIG_FILE = os.path.join(APP_DIR, "vwap_config.json")
IST = timezone(timedelta(hours=5, minutes=30))
CHARTS = ("CE", "PE")
REV_TYPES = ["Any (Bullish / Hammer / Engulfing)", "Hammer / Pin Bar only", "Engulfing only", "Hammer only"]

INDEXES = {  # name: (FYERS index ticker, option root, AutoTrader exchange, data segment, option segment)
    "NIFTY 50": ("NSE:NIFTY50-INDEX", "NIFTY", "NSE", "NSE_CM", "NSE_FO"),
    "NIFTY BANK": ("NSE:NIFTYBANK-INDEX", "BANKNIFTY", "NSE", "NSE_CM", "NSE_FO"),
    "SENSEX": ("BSE:SENSEX-INDEX", "SENSEX", "BSE", "BSE_CM", "BSE_FO"),
}

DEFAULTS = {
    "fyers_app_id": "", "fyers_app_secret": "", "fyers_redirect_uri": "https://trade.fyers.in/api-login/redirect-uri/index.html",
    "fyers_access_token": "", "fyers_auth_code": "", "fyers_login_state": "",
    "at_api_key": "", "at_account": "", "remember": True,
    "index": "NIFTY 50", "mode": "PAPER", "expiry_selection": "Near Expiry", "trade_mode": "Buy Only", "timeframe": 5,
    "lots": 1, "lot_size": 0, "max_capital": 20000.0, "ref_premium": 250.0, "max_open": 1,
    "trade_ce": True, "trade_pe": True, "limit_scope": "TOTAL",
    "use_target_r": True, "r_mult": 2.0, "min_risk": 5.0, "max_risk": 60.0,
    "use_stop_basis": True, "sl_basis": "Band", "sl_trigger": "Touch", "use_fixed_sl": True, "fixed_sl_points": 20.0,
    "use_profit_trail": True, "trail_activation": 50.0, "trail_distance": 15.0, "trail_trigger": "Close",
    "band_mult": 1.0, "rev_type": REV_TYPES[0], "touch_lb": 3, "valid_bars": 3, "disarm_break": True,
    "use_max_trades": True, "max_trades": 3,
    "entry_start": "09:25", "last_entry": "14:45", "force_exit": "15:15",
    "entry_buffer": 1.0, "limit_wait": 3, "max_slip": 2.0, "price_tick": 0.05,
    "auto_reprice": True, "fallback": True, "slippage": 0.0,
    "lock_time": "09:16:05", "refresh_sec": 5, "max_daily_loss": 0.0, "day": "",
}
SECRET_KEYS = ("fyers_app_secret", "fyers_access_token", "fyers_auth_code", "at_api_key", "at_account")


# =============================================================================
# helpers
# =============================================================================
def now_ist():
    return datetime.now(IST)


def parse_hm(s, default):
    try:
        p = [int(x) for x in str(s).strip().split(":")]
        while len(p) < 3:
            p.append(0)
        return dtime(p[0], p[1], p[2])
    except Exception:
        return default


def hhmm(v):
    h, m = [int(x) for x in str(v).split(":")[:2]]
    return h * 60 + m


def fmt_dt(dt):
    return dt.strftime("%Y-%m-%d %H:%M:%S")


def hms(s):
    return s[11:19] if s and len(s) >= 19 else (s or "")


def f2(x):
    return "" if x is None else "%.2f" % x


def round_tick(p, tick=0.05):
    return round(round(float(p) / float(tick)) * float(tick), 2)


def load_cfg(path=CONFIG_FILE):
    cfg = dict(DEFAULTS)
    try:
        with open(path, "r", encoding="utf-8") as f:
            cfg.update(json.load(f))
    except Exception:
        pass
    for k, env in (("fyers_app_id", "FYERS_APP_ID"), ("fyers_app_secret", "FYERS_APP_SECRET"),
                   ("fyers_redirect_uri", "FYERS_REDIRECT_URI"), ("fyers_access_token", "FYERS_ACCESS_TOKEN"),
                   ("at_api_key", "AUTOTRADER_API_KEY"), ("at_account", "AUTOTRADER_ACCOUNT")):
        if not cfg.get(k) and os.environ.get(env):
            cfg[k] = os.environ[env]
    return cfg


def save_cfg(cfg, path=CONFIG_FILE):
    out = dict(cfg)
    if not out.get("remember"):
        for k in SECRET_KEYS:
            out[k] = ""
    with open(path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    try:
        os.chmod(path, 0o600)
    except Exception:
        pass


# =============================================================================
# FYERS market-data client + daily OAuth token
# =============================================================================
class QuoteError(RuntimeError):
    """FYERS quote unavailable; safe to retry before an order is sent."""


class FyersClient:
    BASE = "https://api-t1.fyers.in"

    def __init__(self, app_id, token):
        self.app_id = str(app_id).strip()
        self.token = str(token).strip()
        self.s = requests.Session()
        self.s.headers.update({"Authorization": "%s:%s" % (self.app_id, self.token),
                               "Content-Type": "application/json", "Accept": "application/json"})
        self._lock = threading.Lock()
        self._last = 0.0

    def _request(self, method, path, params=None, body=None, tries=3):
        last = None
        for k in range(tries):
            try:
                with self._lock:
                    gap = time.time() - self._last
                    if gap < 0.22:
                        time.sleep(0.22 - gap)
                    r = self.s.request(method, self.BASE + path, params=params, json=body, timeout=30)
                    self._last = time.time()
                try:
                    js = r.json()
                except ValueError:
                    js = {}
                if r.status_code == 429 or r.status_code >= 500:
                    last = RuntimeError("FYERS HTTP %s: %s" % (r.status_code, r.text[:200]))
                    time.sleep(0.7 * (k + 1))
                    continue
                if r.status_code >= 400:
                    raise RuntimeError("FYERS HTTP %s: %s" % (r.status_code, r.text[:300]))
                if isinstance(js, dict) and js.get("s") == "error":
                    raise RuntimeError("FYERS API error %s: %s" % (js.get("code"), js.get("message")))
                return js
            except requests.RequestException as e:
                last = e
                time.sleep(0.7 * (k + 1))
        raise RuntimeError("FYERS request failed: %s" % last)

    def profile(self):
        return self._request("GET", "/api/v3/profile")

    def intraday(self, sec_id, segment, instrument, interval, frm, to):
        # FYERS timestamps are epoch seconds; candle timestamps mark candle start.
        params = {"symbol": str(sec_id), "resolution": str(interval), "date_format": "0",
                  "range_from": str(int(frm.timestamp())), "range_to": str(int(to.timestamp())), "cont_flag": "1"}
        js = self._request("GET", "/data/history", params=params)
        out = []
        for row in js.get("candles") or []:
            if len(row) < 6:
                continue
            t = datetime.fromtimestamp(float(row[0]), IST).replace(second=0, microsecond=0)
            m = t.hour * 60 + t.minute
            if 9 * 60 + 15 <= m <= 15 * 60 + 30:
                out.append({"t": t, "o": float(row[1]), "h": float(row[2]), "l": float(row[3]),
                            "c": float(row[4]), "v": float(row[5])})
        return out

    def quotes(self, symbols, segment=None):
        syms = [str(x) for x in symbols]
        if not syms:
            return {}
        js = self._request("GET", "/data/quotes", params={"symbols": ",".join(syms)})
        out = {}
        for item in js.get("d") or []:
            v = item.get("v") or {}
            if item.get("s") == "ok" and float(v.get("lp") or 0) > 0:
                out[str(item.get("n") or v.get("symbol") or "")] = float(v["lp"])
        return out

    def quote(self, symbol, segment=None):
        try:
            js = self._request("GET", "/data/quotes", params={"symbols": str(symbol)})
        except Exception as e:
            # First quote in execute_entry happens before any order is submitted.
            raise QuoteError("FYERS quote unavailable for %s: %s" % (symbol, e))
        items = js.get("d") or []
        if not items or items[0].get("s") != "ok":
            raise QuoteError("FYERS quote missing / rejected symbol %s: %s" % (symbol, items[:1]))
        v = items[0].get("v") or {}
        ltp = float(v.get("lp") or 0)
        if ltp <= 0:
            raise QuoteError("FYERS returned invalid LTP for %s" % symbol)
        return {"bid": float(v.get("bid") or ltp), "ask": float(v.get("ask") or ltp), "ltp": ltp}


def fyers_login_url(app_id, redirect_uri):
    if not app_id or not redirect_uri:
        raise RuntimeError("Enter FYERS App ID and Redirect URL first")
    state = secrets.token_urlsafe(16)
    params = {"client_id": app_id, "redirect_uri": redirect_uri, "response_type": "code", "state": state}
    return "https://api-t1.fyers.in/api/v3/generate-authcode?" + urllib.parse.urlencode(params), state


def fyers_exchange_auth_code(app_id, app_secret, auth_code, expected_state=""):
    raw_code = str(auth_code).strip()
    if raw_code.startswith("http://") or raw_code.startswith("https://"):
        q = urllib.parse.parse_qs(urllib.parse.urlparse(raw_code).query)
        returned_state = (q.get("state") or [""])[0]
        if expected_state and returned_state != expected_state:
            raise RuntimeError("FYERS login state mismatch. Click Open FYERS Login again and use the latest redirect URL.")
        auth_code = (q.get("auth_code") or q.get("code") or [""])[0]
    if not all((app_id, app_secret, auth_code)):
        raise RuntimeError("FYERS App ID, App Secret and auth_code are required")
    app_hash = hashlib.sha256((app_id + ":" + app_secret).encode("utf-8")).hexdigest()
    r = requests.post("https://api-t1.fyers.in/api/v3/validate-authcode",
                      json={"grant_type": "authorization_code", "appIdHash": app_hash, "code": auth_code}, timeout=30)
    try:
        js = r.json()
    except ValueError:
        js = {}
    if r.status_code != 200 or js.get("s") != "ok" or not js.get("access_token"):
        raise RuntimeError("FYERS token generation failed (HTTP %s): %s" % (r.status_code, js or r.text[:300]))
    return str(js["access_token"])


def _master_expiry(value):
    """Normalize FYERS symbol-master expiry values (ISO text or epoch seconds/ms)."""
    if value is None or value == "":
        return None
    if isinstance(value, (int, float)) or str(value).strip().replace(".", "", 1).isdigit():
        try:
            n = float(value)
            if n > 10 ** 12:
                n /= 1000.0
            # FYERS JSON expiryDate is an epoch timestamp.
            return datetime.fromtimestamp(n, tz=timezone.utc).date().isoformat()
        except (ValueError, OverflowError, OSError):
            return None
    raw = str(value).strip()
    for fmt in ("%Y-%m-%d", "%d-%m-%Y", "%d/%m/%Y", "%Y/%m/%d",
                "%d-%b-%Y", "%d-%b-%y", "%d%m%Y", "%Y-%m-%d %H:%M:%S"):
        try:
            return datetime.strptime(raw[:19], fmt).date().isoformat()
        except ValueError:
            pass
    try:
        return datetime.fromisoformat(raw.replace("Z", "+00:00")).date().isoformat()
    except ValueError:
        return None


def load_options(root, exchange, log=print):
    """Load FYERS derivative contracts; prefer named-field JSON, with robust CSV fallback."""
    seg = "BSE_FO" if exchange == "BSE" else "NSE_FO"
    cache = os.path.join(APP_DIR, "fyers_opts_%s_%s.json" % (root, date.today().strftime("%Y%m%d")))
    if os.path.exists(cache):
        try:
            cached = json.load(open(cache, "r", encoding="utf-8"))
            if isinstance(cached, list) and cached and all(
                    isinstance(x, dict) and x.get("sec_id") and x.get("expiry") and x.get("otype") in ("CE", "PE")
                    for x in cached):
                return cached
        except Exception:
            pass

    def normalize_record(rec, ticker_hint=""):
        # FYERS JSON uses named fields; accept common aliases for forward compatibility.
        ticker = str(rec.get("symTicker") or rec.get("symbolTicker") or rec.get("symbol") or
                     rec.get("ticker") or ticker_hint or "").strip()
        expiry = _master_expiry(rec.get("expiryDate") or rec.get("expiry_date") or rec.get("expiry"))
        under = str(rec.get("underSym") or rec.get("underlyingSymbol") or rec.get("underlying") or
                    rec.get("underlying_symbol") or "").strip().upper()
        opt = str(rec.get("optType") or rec.get("optionType") or rec.get("option_type") or "").strip().upper()
        strike_raw = rec.get("strikePrice", rec.get("strike", rec.get("strike_price")))
        lot_raw = rec.get("minLotSize", rec.get("minimumLotSize", rec.get("lotSize", rec.get("lot_size", 0))))
        if not ticker or not expiry or under != root.upper() or opt not in ("CE", "PE"):
            return None
        try:
            strike, lot = float(strike_raw), int(float(lot_raw or 0))
        except (TypeError, ValueError):
            return None
        return {"sec_id": ticker, "data_symbol": ticker, "expiry": expiry, "strike": strike,
                "otype": opt, "lot": lot, "symbol": ticker}

    base = "https://public.fyers.in/sym_details/"
    rows = []
    # JSON avoids brittle positional CSV parsing and is the preferred FYERS master format.
    try:
        log("Downloading FYERS %s JSON symbol master ..." % seg)
        resp = requests.get(base + seg + "_sym_master.json", timeout=180)
        resp.raise_for_status()
        payload = resp.json()
        records = payload.items() if isinstance(payload, dict) else enumerate(payload) if isinstance(payload, list) else []
        for key, rec in records:
            if isinstance(rec, dict):
                item = normalize_record(rec, str(key))
                if item:
                    rows.append(item)
    except Exception as e:
        log("FYERS JSON master unavailable/unrecognized; trying CSV: %s" % str(e)[:180])

    if not rows:
        log("Downloading FYERS %s CSV symbol master ..." % seg)
        resp = requests.get(base + seg + ".csv", timeout=180)
        resp.raise_for_status()
        for cols in csv.reader(io.StringIO(resp.text)):
            if not cols:
                continue
            # Standard FYERS order: expiry=8, ticker=9, underlying=13, strike=15, option=16.
            # Also tolerate an optional header row and rows with trailing columns removed.
            try:
                if len(cols) < 17 or cols[0].strip().lower() in ("fytoken", "fy_token"):
                    continue
                expiry = _master_expiry(cols[8].strip())
                ticker = cols[9].strip()
                under = cols[13].strip().upper()
                opt = cols[16].strip().upper()
                strike = float(cols[15])
                lot = int(float(cols[3] or 0))
                if expiry and ticker and under == root.upper() and opt in ("CE", "PE"):
                    rows.append({"sec_id": ticker, "data_symbol": ticker, "expiry": expiry,
                                 "strike": strike, "otype": opt, "lot": lot, "symbol": ticker})
            except (ValueError, IndexError, TypeError):
                continue

    if not rows:
        raise RuntimeError("FYERS %s symbol master downloaded, but no %s CE/PE contracts were recognized. "
                           "The parser now checks JSON and CSV; inspect the master columns/underlying name." % (seg, root))
    # De-duplicate by exact exchange ticker, retaining the first valid row.
    unique = {r["sec_id"]: r for r in rows}
    rows = list(unique.values())
    with open(cache, "w", encoding="utf-8") as f:
        json.dump(rows, f)
    log("Loaded %d %s option contracts from FYERS %s master" % (len(rows), root, seg))
    return rows


def select_contracts(rows, trade_day, spot, root, expiry_selection="Near Expiry"):
    ds = trade_day.strftime("%Y-%m-%d")
    exps = sorted({r["expiry"] for r in rows if r["expiry"] >= ds})
    if not exps:
        raise RuntimeError("No %s expiries on/after %s in the instrument master" % (root, ds))
    mode = str(expiry_selection or "Near Expiry").strip()
    if mode not in ("Near Expiry", "Next Expiry"):
        raise ValueError("Expiry selection must be Near Expiry or Next Expiry")
    exp_index = 0 if mode == "Near Expiry" else 1
    if len(exps) <= exp_index:
        raise RuntimeError("Next Expiry selected, but only one eligible expiry (%s) is available" % exps[0])
    exp = exps[exp_index]
    by = {}
    for r in rows:
        if r["expiry"] == exp:
            by.setdefault(r["strike"], {})[r["otype"]] = r
    pairs = {k: v for k, v in by.items() if "CE" in v and "PE" in v}
    if not pairs:
        raise RuntimeError("No CE/PE pairs for %s expiry %s" % (root, exp))
    strike = min(pairs, key=lambda x: abs(x - spot))
    ed = datetime.strptime(exp, "%Y-%m-%d").date()
    stxt = str(int(strike)) if float(strike).is_integer() else ("%f" % strike).rstrip("0").rstrip(".")
    out = {}
    for ot in ("CE", "PE"):
        r = pairs[strike][ot]
        out[ot] = {"name": ot, "sec_id": str(r["sec_id"]), "data_symbol": str(r.get("data_symbol") or r["sec_id"]), "symbol": r["symbol"], "expiry": exp,
                   "strike": strike, "lot": r["lot"] or 0,
                   "at_symbol": "%s_%s_%s_%s" % (root, ed.strftime("%d-%b-%Y").upper(), ot, stxt)}
    return strike, out


def resample_bars(bars, timeframe, now=None):
    """1-minute candles -> strategy candles anchored at 09:15, labelled by START time.
    A bucket is used once closed (missing 1m candles tolerated)."""
    timeframe = int(timeframe)
    now = now or now_ist()
    if timeframe <= 1:
        return sorted(bars, key=lambda b: b["t"])
    unique = {}
    for c in sorted(bars, key=lambda b: b["t"]):
        st = c["t"].replace(second=0, microsecond=0)
        unique[st] = {**c, "t": st}
    s_open, s_close = 9 * 60 + 15, 15 * 60 + 30
    bins, last_seen = {}, {}
    for c in unique.values():
        st = c["t"]
        m = st.hour * 60 + st.minute
        if m < s_open or m >= s_close:
            continue
        bins.setdefault((st.date(), (m - s_open) // timeframe), []).append(c)
        d = st.date()
        if d not in last_seen or st > last_seen[d]:
            last_seen[d] = st
    out = []
    for (d, bucket), group in sorted(bins.items()):
        group = sorted(group, key=lambda b: b["t"])
        start_min = s_open + bucket * timeframe
        expected = min(timeframe, s_close - start_min)
        b_start = datetime.combine(d, dtime(0, 0), tzinfo=IST) + timedelta(minutes=start_min)
        b_end = b_start + timedelta(minutes=expected)
        if b_end > now:
            continue
        if not (len(group) == expected or last_seen[d] >= b_end or now >= b_end + timedelta(seconds=30)):
            continue
        out.append({"t": b_start, "o": group[0]["o"], "h": max(g["h"] for g in group),
                    "l": min(g["l"] for g in group), "c": group[-1]["c"], "v": sum(g["v"] for g in group)})
    return out


# =============================================================================
# VWAP BAND PULLBACK strategy (port of the Pine script)
# =============================================================================
def build_params(c):
    tm = str(c["trade_mode"]).strip().upper()
    if tm not in ("BUY ONLY", "SELL ONLY", "BOTH"):
        raise ValueError("Trade direction must be Buy Only, Sell Only or Both")
    if int(c["timeframe"]) not in (1, 3, 5, 10, 15):
        raise ValueError("Timeframe must be 1, 3, 5, 10 or 15")
    basis = str(c["sl_basis"]).strip()
    if basis not in ("Band", "VWAP", "Signal Candle"):
        raise ValueError("Stop loss basis must be Band, VWAP or Signal Candle")
    for k, nm in (("sl_trigger", "Stop loss trigger"), ("trail_trigger", "Profit trail trigger")):
        if str(c[k]).strip() not in ("Touch", "Close"):
            raise ValueError("%s must be Touch or Close" % nm)
    if str(c["rev_type"]).strip() not in REV_TYPES:
        raise ValueError("Unknown reversal candle type")
    fixed = float(c["fixed_sl_points"])
    if bool(c["use_fixed_sl"]) and fixed <= 0:
        raise ValueError("Fixed stop-loss points must be greater than zero")
    if bool(c.get("use_target_r", True)) and float(c["r_mult"]) <= 0:
        raise ValueError("Target R multiple must be positive")
    if int(c["touch_lb"]) < 0 or int(c["valid_bars"]) < 1:
        raise ValueError("Touch look-back must be >= 0 and entry validity >= 1 bar")
    if int(c["max_open"]) < 1:
        raise ValueError("Max open positions must be at least 1")
    scope = str(c["limit_scope"]).strip().upper()
    if scope not in ("TOTAL", "PER CHART"):
        raise ValueError("Trade limit scope must be TOTAL or PER CHART")
    if bool(c["use_profit_trail"]) and (float(c["trail_activation"]) <= 0 or float(c["trail_distance"]) <= 0):
        raise ValueError("Trail activation and distance must be positive option points")
    return {
        "tf": int(c["timeframe"]), "use_target": bool(c.get("use_target_r", True)), "r": float(c["r_mult"]), "min_risk": float(c["min_risk"]), "max_risk": float(c["max_risk"]),
        "use_basis": bool(c["use_stop_basis"]), "basis": basis, "sl_trigger": str(c["sl_trigger"]).strip(),
        "use_fixed": bool(c["use_fixed_sl"]), "fixed_points": fixed,
        "use_trail": bool(c["use_profit_trail"]), "trail_act": float(c["trail_activation"]),
        "trail_dist": float(c["trail_distance"]), "trail_trigger": str(c["trail_trigger"]).strip(),
        "band": float(c["band_mult"]), "rev": str(c["rev_type"]).strip(), "touch_lb": int(c["touch_lb"]),
        "valid_bars": int(c["valid_bars"]), "disarm": bool(c["disarm_break"]),
        "long_ok": tm in ("BUY ONLY", "BOTH"), "short_ok": tm in ("SELL ONLY", "BOTH"),
        "chart_on": {"CE": bool(c["trade_ce"]), "PE": bool(c["trade_pe"])},
        "use_max_trades": bool(c["use_max_trades"]), "max_trades": int(c["max_trades"]), "scope": scope,
        "start_min": hhmm(c["entry_start"]), "last_min": hhmm(c["last_entry"]), "force_min": hhmm(c["force_exit"]),
        "ref_premium": float(c["ref_premium"]), "max_capital": float(c["max_capital"]), "max_open": int(c["max_open"]),
    }


def compute_records(bars, P):
    """Per-bar indicator records for ONE option chart (completed bars, oldest first):
    daily-anchored volume-weighted VWAP and +/- band_mult std-dev bands (same maths as ta.vwap), plus candle patterns."""
    recs = []
    cur = None
    cv = cpv = cpv2 = 0.0
    n = 0
    spv = spv2 = 0.0
    prev = None
    for b in bars:
        d = b["t"].date()
        if d != cur:
            cur = d
            cv = cpv = cpv2 = 0.0
            n, spv, spv2 = 0, 0.0, 0.0
        o, h, l, c, v = b["o"], b["h"], b["l"], b["c"], max(0.0, b.get("v", 0.0))
        src = (h + l + c) / 3.0
        cv += v
        cpv += v * src
        cpv2 += v * src * src
        n += 1
        spv += src
        spv2 += src * src
        if cv > 0:
            vw = cpv / cv
            var = cpv2 / cv - vw * vw
        else:                                   # no volume at all yet -> equal weights
            vw = spv / n
            var = spv2 / n - vw * vw
        sd = math.sqrt(var) if var > 0 else 0.0
        upper, lower = vw + P["band"] * sd, vw - P["band"] * sd
        body, rng = abs(c - o), h - l
        low_w, up_w = min(o, c) - l, h - max(o, c)
        hammer = rng > 0 and low_w >= 2 * body and up_w <= max(body, rng * 0.1)
        shoot = rng > 0 and up_w >= 2 * body and low_w <= max(body, rng * 0.1)
        if prev is not None:
            bull_eng = c > o and prev["c"] < prev["o"] and c >= prev["o"] and o <= prev["c"]
            bear_eng = c < o and prev["c"] > prev["o"] and c <= prev["o"] and o >= prev["c"]
        else:
            bull_eng = bear_eng = False
        if P["rev"] == "Hammer only":
            # Strict directional hammer filter: bullish hammer for BUY signals and
            # bearish shooting-star counterpart for SELL signals. Existing modes
            # below retain their original behaviour unchanged.
            rl, rs = (hammer and c > o), (shoot and c < o)
        elif P["rev"] == "Hammer / Pin Bar only":
            rl, rs = hammer, shoot
        elif P["rev"] == "Engulfing only":
            rl, rs = bull_eng, bear_eng
        else:
            rl, rs = (c > o or hammer or bull_eng), (c < o or shoot or bear_eng)
        recs.append({"t": b["t"], "m": b["t"].hour * 60 + b["t"].minute, "o": o, "h": h, "l": l, "c": c,
                     "vwap": vw, "upper": upper, "lower": lower, "rev_long": bool(rl), "rev_short": bool(rs)})
        prev = {"o": o, "c": c}
    return recs


class Machine:
    """Per-chart strategy state machine, a line-by-line port of the Pine logic (BUY = 'L' side, SELL = 'S' side).
    on_close(rec) is called once for every COMPLETED candle.  The caller reports real/simulated events:
      on_fill(side, price)  - a stop-entry order was filled
      position_closed()     - the position was exited
    and acts on the returned actions: ("order", side, info) ("cancel", side, why) ("blocked", side, why) ("close", reason)."""

    def __init__(self, P, chart):
        self.P, self.chart = P, chart
        self.day = None
        self.bar_no = -1
        self.pos = None
        self._filled_s = None
        self.reset_day()

    def reset_day(self):
        self.armed = {"L": False, "S": False}
        self.arm_bar = {"L": -1, "S": -1}
        self.pulled = {"L": False, "S": False}
        self.since_touch = {"L": 10 ** 6, "S": 10 ** 6}
        self.pend = {"L": None, "S": None}
        self._filled_s = None

    def on_fill(self, s, price):
        p = self.pend[s]
        self.pos = {"sign": 1 if s == "L" else -1, "side": s, "avg": float(price), "sl": float(p["sl"]), "tp": float(p["tp"]) if p.get("tp") is not None else None,
                    "peak": None, "trail_active": False, "trig": self.P["sl_trigger"]}
        self.pend = {"L": None, "S": None}
        self._filled_s = s

    def position_closed(self):
        self.pos = None

    def on_close(self, r, allow=None):
        P, acts = self.P, []
        d = r["t"].date()
        if d != self.day:                                   # daily reset
            self.day = d
            self.reset_day()
        self.bar_no += 1
        m, c, h, l = r["m"], r["c"], r["h"], r["l"]
        upper, lower, vwap = r["upper"], r["lower"], r["vwap"]
        is_sq = m >= P["force_min"]
        in_entry = P["start_min"] <= m < P["last_min"]
        flat = self.pos is None
        en = {"L": P["long_ok"] and P["chart_on"][self.chart], "S": P["short_ok"] and P["chart_on"][self.chart]}
        # Arm only on a completed close outside the outer VWAP band. Do not count
        # the breakout candle itself as the pullback.
        if en["L"] and flat and not self.pend["L"] and c > upper and not self.armed["L"]:
            self.armed["L"] = True
            self.arm_bar["L"] = self.bar_no
            self.pulled["L"] = False
            self.since_touch["L"] = 10 ** 6
        if en["S"] and flat and not self.pend["S"] and c < lower and not self.armed["S"]:
            self.armed["S"] = True
            self.arm_bar["S"] = self.bar_no
            self.pulled["S"] = False
            self.since_touch["S"] = 10 ** 6
        # Pullback reaches VWAP or deeper into the VWAP channel.
        # BUY: after upper-band breakout, price retraces down to VWAP (or lower band).
        # SELL: after lower-band breakout, price retraces up to VWAP (or upper band).
        # A close beyond the opposite outer band is invalidated below.
        touch = {"L": self.armed["L"] and self.bar_no > self.arm_bar["L"] and l <= vwap,
                 "S": self.armed["S"] and self.bar_no > self.arm_bar["S"] and h >= vwap}
        for s in ("L", "S"):
            if touch[s]:
                self.pulled[s] = True
                self.since_touch[s] = 0
            elif self.pulled[s]:
                self.since_touch[s] += 1
        recent = {s: self.pulled[s] and self.since_touch[s] <= P["touch_lb"] for s in ("L", "S")}
        # fill bookkeeping
        if self._filled_s:
            s, self._filled_s = self._filled_s, None
            self.armed[s] = False
            if self.pos:
                self.pos["peak"] = h if s == "L" else l
        # pending order cancellation
        for s in ("L", "S"):
            p = self.pend[s]
            if not p:
                continue
            why = None
            if self.bar_no - p["bar"] >= P["valid_bars"]:
                why = "order validity (%d bars) over" % P["valid_bars"]
            elif (s == "L" and c < p["sl"]) or (s == "S" and c > p["sl"]):
                why = "candle closed beyond the stop level"
            elif is_sq:
                why = "square-off time"
            if why:
                self.pend[s] = None
                acts.append(("cancel", s, why))
        # setup
        can = flat and not self.pend["L"] and not self.pend["S"] and in_entry and not is_sq
        if P["use_fixed"]:
            cand = {"L": h - P["fixed_points"], "S": l + P["fixed_points"]}
        elif P["use_basis"]:
            cand = {"L": {"Band": lower, "VWAP": vwap, "Signal Candle": l}[P["basis"]],
                    "S": {"Band": upper, "VWAP": vwap, "Signal Candle": h}[P["basis"]]}
        else:
            cand = {"L": l, "S": h}
        risk = {"L": h - cand["L"], "S": cand["S"] - l}
        ok = {s: risk[s] > 0 and risk[s] >= P["min_risk"] and (P["max_risk"] == 0 or risk[s] <= P["max_risk"]) for s in ("L", "S")}
        # Reversal candle may form anywhere inside the VWAP channel after the pullback.
        # It does NOT need to close back outside the breakout band.
        setup = {"L": en["L"] and can and self.armed["L"] and recent["L"] and c >= lower and r["rev_long"] and ok["L"],
                 "S": en["S"] and can and self.armed["S"] and recent["S"] and c <= upper and r["rev_short"] and ok["S"]}
        for s in ("L", "S"):
            if not setup[s]:
                continue
            ent = h if s == "L" else l
            why = allow(self.chart, s, ent) if allow else None
            if why:
                acts.append(("blocked", s, why))
                continue
            sl = cand[s]
            tp = (ent + P["r"] * (ent - sl) if s == "L" else ent - P["r"] * (sl - ent)) if P.get("use_target", True) else None
            self.pend[s] = {"entry": ent, "sl": sl, "tp": tp, "bar": self.bar_no, "t": r["t"], "attempts": 0,
                            "signal_high": h, "signal_low": l, "signal_open": r["o"], "signal_close": c,
                            "pullback_band": vwap, "pullback_reference": "VWAP (or deeper to outer band)"}
            acts.append(("order", s, dict(self.pend[s])))
        # setup invalidation
        if P["disarm"]:
            if self.armed["L"] and not self.pend["L"] and flat and c < lower:
                self.armed["L"] = False
                self.pulled["L"] = False
                self.since_touch["L"] = 10 ** 6
            if self.armed["S"] and not self.pend["S"] and flat and c > upper:
                self.armed["S"] = False
                self.pulled["S"] = False
                self.since_touch["S"] = 10 ** 6
        # profit lock + auto trail, close-based stop
        pos = self.pos
        if pos:
            sign = pos["sign"]
            px = (h if P["trail_trigger"] == "Touch" else c) if sign == 1 else (l if P["trail_trigger"] == "Touch" else c)
            if pos["peak"] is None:
                pos["peak"] = px
            pos["peak"] = max(pos["peak"], px) if sign == 1 else min(pos["peak"], px)
            move = (pos["peak"] - pos["avg"]) if sign == 1 else (pos["avg"] - pos["peak"])
            active = P["use_trail"] and move >= P["trail_act"]
            if active:
                cand_sl = pos["peak"] - P["trail_dist"] if sign == 1 else pos["peak"] + P["trail_dist"]
                pos["sl"] = max(pos["sl"], cand_sl) if sign == 1 else min(pos["sl"], cand_sl)
            pos["trail_active"] = bool(active)
            pos["trig"] = P["trail_trigger"] if active else P["sl_trigger"]
            if pos["trig"] == "Close" and ((sign == 1 and c <= pos["sl"]) or (sign == -1 and c >= pos["sl"])):
                acts.append(("close", "TRAILING STOP (candle close)" if active else "STOP LOSS (candle close)"))
        # square-off time
        if is_sq:
            self.armed = {"L": False, "S": False}
        return acts


def intrabar_exit(ps, r):
    """Protective stop / target for a position during candle r (levels fixed at the previous candle close, like strategy.exit).
    Touch trigger: stop is intrabar.  Close trigger: no intrabar stop (the Machine issues a market close at candle close)."""
    o, h, l = r["o"], r["h"], r["l"]
    sl, tp, sign = ps["sl"], ps["tp"], ps["sign"]
    touch = ps.get("trig", "Touch") == "Touch" and sl is not None
    reason = "TRAILING STOP" if ps.get("trail_active") else "STOP LOSS"
    near_high = abs(h - o) < abs(o - l)
    if sign == 1:
        if touch and o <= sl:
            return o, reason + " (gap)"
        if tp is not None and o >= tp:
            return o, "TARGET (gap)"
        hit_sl, hit_tp = touch and l <= sl, tp is not None and h >= tp
        if hit_sl and hit_tp:
            return (tp, "TARGET") if near_high else (sl, reason)
        if hit_tp:
            return tp, "TARGET"
        if hit_sl:
            return sl, reason
    else:
        if touch and o >= sl:
            return o, reason + " (gap)"
        if tp is not None and o <= tp:
            return o, "TARGET (gap)"
        hit_sl, hit_tp = touch and h >= sl, tp is not None and l <= tp
        if hit_sl and hit_tp:
            return (sl, reason) if near_high else (tp, "TARGET")
        if hit_tp:
            return tp, "TARGET"
        if hit_sl:
            return sl, reason
    return None


def simulate_day(recs_by_chart, P, qty, day, final=True):
    """Bar-by-bar replay of one day on both option charts, TradingView order timing: setup at candle close -> stop-entry
    live for N bars -> fill intrabar at the trigger (gap = open) -> stop / target active from the next candle ->
    trail and close-stops evaluated at candle close, executed at the next open.  Returns (trades, events, machines)."""
    idx = {ch: {r["t"]: r for r in recs_by_chart.get(ch, []) if r["t"].date() == day} for ch in CHARTS}
    times = sorted(set(idx["CE"]) | set(idx["PE"]))
    tf = timedelta(minutes=P["tf"])
    mach = {ch: Machine(P, ch) for ch in CHARTS}
    pos = {ch: None for ch in CHARTS}
    exit_next = {ch: None for ch in CHARTS}
    counts = {"CE": 0, "PE": 0}
    trades, events = [], []

    def ev(t, ch, kind, text):
        events.append({"time": fmt_dt(t), "leg": ch, "kind": kind, "text": text})

    def limits(ch, s, px, at_fill):
        if P["use_max_trades"]:
            used = counts[ch] if P["scope"] == "PER CHART" else sum(counts.values())
            if used >= P["max_trades"]:
                return "max trades per day reached"
        other = "PE" if ch == "CE" else "CE"
        busy = 1 if pos[other] else 0
        if not at_fill and (mach[other].pend["L"] or mach[other].pend["S"]):
            busy = 1
        if busy >= P["max_open"]:
            return "max open positions reached"
        if s == "L":
            if px > P["ref_premium"]:
                return "premium %.2f above ceiling %.2f" % (px, P["ref_premium"])
            if qty * px > P["max_capital"]:
                return "capital cap exceeded"
        return None

    def allow(ch, s, ent):
        return limits(ch, s, ent, False)

    def close_trade(ch, t, px, reason):
        ps = pos[ch]
        pos[ch] = None
        mach[ch].position_closed()
        px = float(px)
        ps.update(exit_t=t, exit=px, reason=reason, status="CLOSED", pnl=ps["sign"] * (px - ps["entry"]) * ps["qty"])
        trades.append(ps)
        ev(t, ch, "EXIT", "%s @ %.2f" % (reason, px))

    for t in times:
        for ch in CHARTS:
            r = idx[ch].get(t)
            if r is None:
                continue
            mc, m = mach[ch], r["m"]
            if pos[ch]:
                px = reason = None
                if m >= P["force_min"]:
                    px, reason = r["o"], "FORCE EXIT"
                elif exit_next[ch]:
                    px, reason = r["o"], exit_next[ch]
                else:
                    res = intrabar_exit(pos[ch], r)
                    if res:
                        px, reason = res
                if px is not None:
                    close_trade(ch, t, px, reason)
                    exit_next[ch] = None
            elif m < P["force_min"]:
                for s in ("L", "S"):
                    p = mc.pend[s]
                    if not p:
                        continue
                    if not ((r["h"] >= p["entry"]) if s == "L" else (r["l"] <= p["entry"])):
                        continue
                    fill = max(r["o"], p["entry"]) if s == "L" else min(r["o"], p["entry"])
                    why = limits(ch, s, fill, True)
                    if why:
                        mc.pend[s] = None
                        ev(t, ch, "BLOCKED", "%s stop-entry skipped at fill: %s" % ("BUY" if s == "L" else "SELL", why))
                        continue
                    mc.on_fill(s, fill)
                    sign = 1 if s == "L" else -1
                    counts[ch] += 1
                    pos[ch] = {"chart": ch, "sign": sign, "action": "BUY" if sign == 1 else "SELL", "sig_t": p["t"], "entry_t": t,
                               "entry": float(fill), "sl0": p["sl"], "sl": p["sl"], "tp": p["tp"], "qty": qty, "exit_t": None,
                               "exit": None, "reason": "", "status": "OPEN", "pnl": 0.0, "trail_active": False,
                               "trig": P["sl_trigger"]}
                    ev(t, ch, "ENTRY", "%s stop-entry filled @ %.2f (trigger %.2f) | SL %.2f | target %s" % (
                        pos[ch]["action"], fill, p["entry"], p["sl"], f2(p["tp"])))
                    break
            acts = mc.on_close(r, allow)
            ps = pos[ch]
            if ps and mc.pos:
                if abs(mc.pos["sl"] - ps["sl"]) > 1e-9:
                    ev(t + tf, ch, "TRAIL", "profit lock / trail: stop %.2f -> %.2f (best price %.2f)" % (ps["sl"], mc.pos["sl"], mc.pos["peak"]))
                ps["sl"], ps["trail_active"], ps["trig"] = mc.pos["sl"], mc.pos["trail_active"], mc.pos["trig"]
            for a in acts:
                word = "BUY" if a[1] == "L" else "SELL"
                if a[0] == "order":
                    p = a[2]
                    ev(t + tf, ch, "SETUP", "%s signal candle O %.2f H %.2f L %.2f C %.2f | pullback retest %.2f | entry trigger %s %.2f | SL %.2f | target %s | valid %d bars" % (
                        word, p["signal_open"], p["signal_high"], p["signal_low"], p["signal_close"], p["pullback_band"],
                        "HIGH BREAK" if a[1] == "L" else "LOW BREAK", p["entry"], p["sl"], f2(p["tp"]), P["valid_bars"]))
                elif a[0] == "cancel":
                    ev(t + tf, ch, "CANCEL", "%s pending order cancelled: %s" % (word, a[2]))
                elif a[0] == "blocked":
                    ev(t + tf, ch, "BLOCKED", "%s setup skipped: %s" % (word, a[2]))
                elif a[0] == "close" and pos[ch]:
                    exit_next[ch] = a[1]
    last = {ch: (max(idx[ch]) if idx[ch] else None) for ch in CHARTS}
    for ch in CHARTS:
        if pos[ch]:
            lr = idx[ch][last[ch]]
            if final:
                close_trade(ch, last[ch], lr["c"], "EOD CLOSE (last candle)")
            else:
                ps = pos[ch]
                ps["pnl"] = ps["sign"] * (lr["c"] - ps["entry"]) * ps["qty"]
                trades.append(ps)
    trades.sort(key=lambda x: x["entry_t"])
    return trades, events, mach


# =============================================================================
# AutoTrader Web client + order helpers
# =============================================================================
BROKER_LOCK = threading.RLock()
UNKNOWN_ORDER = {"status": "UNKNOWN", "filled": 0, "pending": 0, "average": 0.0, "message": ""}
TERMINAL = ("COMPLETE", "CANCELLED", "REJECTED")


def _ov(obj, *names, default=None):
    for n in names:
        v = getattr(obj, n, None)
        if v is not None:
            return v
    return default


class ATClient:
    def __init__(self, api_key, account):
        try:
            from com.dakshata.autotrader.api.AutoTrader import AutoTrader
        except ImportError:
            raise RuntimeError("AutoTrader library missing: pip install AutoTrader-Web-API-Stocks-Developer")
        if not api_key or not account:
            raise RuntimeError("AutoTrader API key and account nickname are required")
        self.client = AutoTrader.create_instance(api_key, AutoTrader.SERVER_URL)
        self.account = account
        self._rl = 0.0
        # Position and order reads are shared across startup, dashboard refresh and live management.
        # Cache them and back off hard after HTTP 429 to avoid API hammering.
        self._positions_cache = None
        self._positions_cache_at = 0.0
        self._positions_cache_ttl = 15.0
        self._orders_cache = {}
        self._orders_cache_at = 0.0
        self._orders_cache_ttl = 4.0
        self._at_retry_after = 0.0
        self._positions_last_error = ""
        self._positions_lock = threading.RLock()

    def _wait(self):
        gap = time.time() - self._rl
        if gap < 1.35:
            time.sleep(1.35 - gap)
        self._rl = time.time()

    @staticmethod
    def _http_status(exc):
        response = getattr(exc, "response", None)
        return getattr(response, "status_code", None)

    @staticmethod
    def _is_rate_limit(exc, msg=""):
        status = ATClient._http_status(exc)
        text = "%s %s" % (msg, exc or "")
        low = text.lower()
        return status == 429 or "429" in low or "too many requests" in low or "rate limit" in low

    def _note_rate_limit(self, exc, msg=""):
        if self._is_rate_limit(exc, msg):
            self._at_retry_after = max(self._at_retry_after, time.time() + 60.0)
            return True
        return False

    def _read_positions_cached(self, force=False):
        """Return normalized AutoTrader position rows with TTL and 429 backoff.

        On a rate-limit response, retain the last good snapshot. If no snapshot
        exists, surface a clear error and do not pretend the account is flat.
        """
        with self._positions_lock:
            now = time.time()
            if (not force and self._positions_cache is not None and
                    now - self._positions_cache_at < self._positions_cache_ttl):
                return [dict(x) for x in self._positions_cache]
            if now < self._at_retry_after:
                if self._positions_cache is not None:
                    return [dict(x) for x in self._positions_cache]
                raise RuntimeError("AutoTrader positions rate-limited; retry in %d seconds" %
                                   max(1, int(self._at_retry_after - now)))
            try:
                with BROKER_LOCK:
                    self._wait()
                    r = self.client.read_platform_positions(self.account)
                if not r.success():
                    msg = str(r.message or "positions request rejected")
                    if self._note_rate_limit(None, msg):
                        self._positions_last_error = msg
                        if self._positions_cache is not None:
                            return [dict(x) for x in self._positions_cache]
                        raise RuntimeError("AutoTrader positions HTTP 429 (%s); paused retries for 60 seconds" % msg)
                    raise RuntimeError("AutoTrader read positions failed: %s" % msg)
                rows = []
                for p in (r.result or []):
                    rows.append({"symbol": str(_ov(p, "independent_symbol", "independentSymbol", default="") or ""),
                                 "cat": "%s/%s" % (_ov(p, "category", default=""), _ov(p, "type", default="")),
                                 "net": int(_ov(p, "net_quantity", "netQuantity", default=0) or 0),
                                 "buy_avg": float(_ov(p, "buy_avg_price", "buyAvgPrice", default=0) or 0),
                                 "sell_avg": float(_ov(p, "sell_avg_price", "sellAvgPrice", default=0) or 0),
                                 "ltp": float(_ov(p, "ltp", default=0) or 0),
                                 "pnl": float(_ov(p, "pnl", "mtm", default=0) or 0)})
                if any(str(x["cat"]).startswith("NET") for x in rows):
                    rows = [x for x in rows if str(x["cat"]).startswith("NET")]
                self._positions_cache = [dict(x) for x in rows]
                self._positions_cache_at = time.time()
                self._at_retry_after = 0.0
                self._positions_last_error = ""
                return rows
            except Exception as exc:
                msg = str(exc)
                if self._note_rate_limit(exc, msg):
                    self._positions_last_error = msg
                    if self._positions_cache is not None:
                        return [dict(x) for x in self._positions_cache]
                    raise RuntimeError("AutoTrader positions HTTP 429 (%s); paused retries for 60 seconds" % msg) from exc
                raise

    def _ok(self, resp, label):
        if not resp.success():
            msg = str(resp.message or "unknown error")
            if self._note_rate_limit(None, msg):
                raise RuntimeError("%s rate-limited (429): %s; paused 60s" % (label, msg))
            raise RuntimeError("%s failed: %s" % (label, msg))
        return resp.result

    def place_limit(self, trade_type, exchange, symbol, qty, price):
        with BROKER_LOCK:
            self._wait()
            r = self.client.place_regular_order(self.account, exchange, symbol, trade_type, "LIMIT",
                                                "INTRADAY", int(qty), float(price), 0.0)
        return str(self._ok(r, "LIMIT order"))

    def place_stoploss_limit(self, trade_type, exchange, symbol, qty, limit_price, trigger_price):
        """Place an exchange/broker-held SL-L protective order through AutoTrader."""
        with BROKER_LOCK:
            self._wait()
            r = self.client.place_regular_order(self.account, exchange, symbol, trade_type, "STOP_LOSS",
                                                "INTRADAY", int(qty), float(limit_price), float(trigger_price))
        return str(self._ok(r, "STOP_LOSS protective order"))

    @staticmethod
    def _snap(o):
        return {"id": str(_ov(o, "id", default="") or ""),
                "symbol": str(_ov(o, "independent_symbol", "independentSymbol", default="") or ""),
                "side": str(_ov(o, "trade_type", "tradeType", default="") or "").upper(),
                "status": str(_ov(o, "status", default="UNKNOWN")).upper(),
                "quantity": int(_ov(o, "quantity", default=0) or 0),
                "filled": int(_ov(o, "filled_quantity", "filledQuantity", default=0) or 0),
                "pending": int(_ov(o, "pending_quantity", "pendingQuantity", default=0) or 0),
                "average": float(_ov(o, "average_price", "averagePrice", default=0) or 0),
                "price": float(_ov(o, "price", default=0) or 0),
                "message": str(_ov(o, "status_message", "statusMessage", default="") or "")}

    def orders_by_id(self, force=False):
        with self._positions_lock:
            now = time.time()
            if not force and now - self._orders_cache_at < self._orders_cache_ttl:
                return {k: dict(v) for k, v in self._orders_cache.items()}
            if not force and now < self._at_retry_after:
                return {k: dict(v) for k, v in self._orders_cache.items()}
            try:
                with BROKER_LOCK:
                    self._wait()
                    r = self.client.read_platform_orders(self.account)
                if not r.success():
                    msg = str(r.message or "orders request rejected")
                    if self._note_rate_limit(None, msg):
                        return {k: dict(v) for k, v in self._orders_cache.items()}
                    raise RuntimeError("AutoTrader read orders failed: %s" % msg)
                snaps = {s["id"]: s for s in (self._snap(o) for o in (r.result or [])) if s["id"]}
                self._orders_cache = {k: dict(v) for k, v in snaps.items()}
                self._orders_cache_at = time.time()
                return snaps
            except Exception as exc:
                if self._note_rate_limit(exc, str(exc)):
                    return {k: dict(v) for k, v in self._orders_cache.items()}
                raise

    def order_snapshot(self, oid):
        return self.orders_by_id().get(str(oid)) or dict(UNKNOWN_ORDER)

    def positions_net(self):
        rows = self._read_positions_cached()
        out = {}
        for row in rows:
            sym = row["symbol"]
            out[sym] = out.get(sym, 0) + int(row["net"])
        return out

    def positions_rows(self):
        return self._read_positions_cached()

    def cancel(self, oid):
        with BROKER_LOCK:
            self._wait()
            r = self.client.cancel_order_by_platform_id(self.account, str(oid))
        return self._ok(r, "Cancel order")

    def modify_price(self, oid, price):
        with BROKER_LOCK:
            self._wait()
            r = self.client.modify_order_by_platform_id(self.account, str(oid), price=float(price))
        return self._ok(r, "Modify order")

    def square_off(self, exchange, symbol):
        if self.positions_net().get(symbol, 0) == 0:
            return "Already flat; no square-off sent."
        with BROKER_LOCK:
            self._wait()
            r = self.client.square_off_position(self.account, "NET", "MIS", exchange, symbol)
        return self._ok(r, "Square-off")


def wait_for_order(at, oid, seconds, poll=1.5):
    end = time.time() + seconds
    snap = dict(UNKNOWN_ORDER)
    while time.time() < end:
        snap = at.order_snapshot(oid)
        if snap["status"] in TERMINAL:
            return snap
        time.sleep(poll)
    return at.order_snapshot(oid)


def cancel_and_reconcile(at, oid, wait=8.0, poll=1.5):
    snap = at.order_snapshot(oid)
    if snap["status"] in TERMINAL:
        return snap
    at.cancel(oid)
    end = time.time() + wait
    while time.time() < end:
        snap = at.order_snapshot(oid)
        if snap["status"] in TERMINAL:
            return snap
        time.sleep(poll)
    raise RuntimeError("Order %s cancellation not confirmed - check the broker order book" % oid)


def execute_entry(dc, at, C, log, trade_type, exchange, symbol, sec_id, segment, qty,
                  max_capital=None, max_premium=None, max_price=None, min_price=None):
    """LIMIT entry. BUY: max_price is a HARD CEILING for the first limit, the reprice and the fallback.
    SELL: min_price is the matching HARD FLOOR.
    The FIRST quote is fetched before any order exists: if it fails, QuoteError is raised and nothing was sent
    (the caller may retry).  Quote failures AFTER an order was sent never abort the function - booked fills are kept."""
    tick = float(C["price_tick"])
    remaining, filled_total, value = int(qty), 0, 0.0
    ids = []

    def book(snap):
        nonlocal remaining, filled_total, value
        f = max(0, min(int(snap["filled"]), remaining))
        if f > 0 and float(snap["average"]) > 0:
            filled_total += f
            value += f * float(snap["average"])
            remaining -= f

    def clamp(p):
        p = round_tick(p, tick)
        if trade_type == "BUY" and max_price is not None:
            p = min(p, round_tick(max_price, tick))
        if trade_type == "SELL" and min_price is not None:
            p = max(p, round_tick(min_price, tick))
        return p

    q = dc.quote(sec_id, segment)                      # QuoteError here = no order sent yet
    price = clamp(q["ask"] if trade_type == "BUY" else q["bid"])
    if trade_type == "BUY" and max_premium is not None and price > float(max_premium):
        raise RuntimeError("Premium filter: %s ask Rs %.2f above Rs %.2f ceiling. No order sent." % (symbol, price, float(max_premium)))
    if trade_type == "BUY" and max_capital is not None and remaining * price > float(max_capital):
        raise RuntimeError("Capital guard: needs about Rs %.0f, limit Rs %.0f. No order sent." % (remaining * price, float(max_capital)))
    oid = at.place_limit(trade_type, exchange, symbol, remaining, price)
    ids.append(oid)
    log("ENTRY LIMIT %s %s qty=%d price=%.2f id=%s" % (trade_type, symbol, remaining, price, oid))
    wait_s = float(C["limit_wait"])
    snap = wait_for_order(at, oid, wait_s)
    if snap["status"] not in TERMINAL and C["auto_reprice"]:
        try:
            q2 = dc.quote(sec_id, segment)
            step = min(0.5, float(C["max_slip"]))
            rp = clamp(q2["ask"] + step if trade_type == "BUY" else max(tick, q2["bid"] - step))
            if trade_type == "BUY" and max_premium is not None and rp > float(max_premium):
                log("REPRICE blocked by premium ceiling.")
            elif rp != price:
                at.modify_price(oid, rp)
                log("ENTRY REPRICE %s -> %.2f" % (oid, rp))
        except Exception as e:
            log("Reprice skipped: %s" % e)
        snap = wait_for_order(at, oid, wait_s)
    if snap["status"] not in TERMINAL:
        snap = cancel_and_reconcile(at, oid)
    book(snap)
    if snap["status"] == "REJECTED":
        log("ENTRY REJECTED %s: %s" % (oid, snap.get("message", "")))
    elif remaining > 0 and C["fallback"]:
        try:
            q3 = dc.quote(sec_id, segment)
            slip = float(C["max_slip"])
            fp = clamp(q3["ask"] + slip if trade_type == "BUY" else max(tick, q3["bid"] - slip))
            if trade_type == "BUY" and max_premium is not None and fp > float(max_premium):
                log("Fallback blocked by premium ceiling.")
            elif trade_type == "BUY" and max_capital is not None and value + remaining * fp > float(max_capital):
                log("Fallback blocked by capital cap.")
            else:
                fid = at.place_limit(trade_type, exchange, symbol, remaining, fp)
                ids.append(fid)
                log("FALLBACK MARKETABLE-LIMIT %s qty=%d limit=%.2f id=%s" % (trade_type, remaining, fp, fid))
                fs = wait_for_order(at, fid, float(C["limit_wait"]))
                if fs["status"] not in TERMINAL:
                    fs = cancel_and_reconcile(at, fid)
                book(fs)
        except QuoteError as e:
            log("Fallback skipped (quote unavailable): %s" % e)
    avg = value / filled_total if filled_total else 0.0
    if remaining > 0:
        log("ENTRY NOT FULL: filled %d/%d; the remainder is not chased beyond the price cap." % (filled_total, qty))
    return {"filled": filled_total, "average": avg, "order_ids": ids}


# =============================================================================
# runner
# =============================================================================
class StopRun(Exception):
    pass


class Runner(threading.Thread):
    def __init__(self, cfg, log_fn=print, fyers=None, at=None, chain=None, now_fn=None, sleep_fn=None, state_dir=None):
        super().__init__(daemon=True)
        self.cfg = dict(cfg)
        self.log_fn = log_fn
        self.dc, self.at, self.chain = fyers, at, chain
        self.now = now_fn or now_ist
        self._sleep = sleep_fn or time.sleep
        self.state_dir = state_dir or APP_DIR
        self.async_entry = True
        self.stop_ev = threading.Event()
        self.lock = threading.RLock()
        self.status = "Idle"
        self.trade_day = None
        self.live_day = False
        self.spot = None
        self.atm = None
        self.legs = {}
        self.mach = None
        self.trades = []
        self.replay = []
        self.signals = []
        self.day = {"pnl": 0.0, "count": {"CE": 0, "PE": 0}, "halted": False}
        self.alert = ""
        self.pos_rows, self.pos_msg = [], ""
        self._busy = False
        self._tl = {}
        self._orders_cache, self._ord_ts = {}, 0.0
        self.qty = 0

    # ---- plumbing ----
    def log(self, m):
        try:
            self.log_fn(m)
        except Exception:
            pass

    def _throttled(self, key, msg, every=30):
        t = time.time()
        if t - self._tl.get(key, 0) >= every:
            self._tl[key] = t
            self.log(msg)

    def stop(self):
        self.stop_ev.set()

    def _check(self):
        if self.stop_ev.is_set():
            raise StopRun()

    def _dt(self, d, t):
        return datetime.combine(d, t, tzinfo=IST)

    def _wait_until(self, dt, msg):
        while self.now() < dt:
            self._check()
            self.status = "%s (%s)" % (msg, str(dt - self.now()).split(".")[0])
            self._sleep(1)

    def _parse(self):
        c = self.cfg
        self.P = build_params(c)
        self.TF = self.P["tf"]
        self.mode = c["mode"]
        self.idx = INDEXES[c["index"]]
        self.t_lock = parse_hm(c["lock_time"], dtime(9, 16, 5))
        self.t_force = parse_hm(c["force_exit"], dtime(15, 15))
        self.tick = float(c["price_tick"])

    # ---- main ----
    def run(self):
        try:
            self._main()
        except StopRun:
            self.status = "Stopped"
            self.log("Stopped by user")
        except Exception as e:
            self.log("ERROR: %s" % e)
            self.log(traceback.format_exc())
            self.status = "ERROR: %s" % e

    def _main(self):
        c = self.cfg
        self._parse()
        if self.dc is None:
            if not c.get("fyers_app_id") or not c.get("fyers_access_token"):
                raise RuntimeError("FYERS App ID / access token missing. Open FYERS Login and generate today's token in Settings.")
            self.dc = FyersClient(c["fyers_app_id"], c["fyers_access_token"])
        self.status = "Checking FYERS market-data login ..."
        try:
            p = self.dc.profile()
            self.log("FYERS market-data login OK: %s" % (p.get("data", {}).get("name") or p.get("name") or "profile verified"))
        except Exception as e:
            raise RuntimeError("FYERS login failed: %s" % e)
        if self.at is None and self.mode == "LIVE":
            try:
                self.at = ATClient(c["at_api_key"], c["at_account"])
                held = {k: v for k, v in self.at.positions_net().items() if v}
                self.log("AutoTrader execution connection OK; account holds %d open position(s)" % len(held))
            except Exception as e:
                raise RuntimeError("AutoTrader: %s" % e)
        self._resolve_day()
        self._lock_contracts()
        self._load_state_trades()
        self.status = "Loading candles and replaying the day ..."
        self._recompute(prime=True)
        if self.mode == "LIVE":
            self._reconcile_start()
        self._refresh_positions()
        self._save_state()
        if self.live_day:
            self._live_loop()
        else:
            self.status = "Day summary (%s) - replay only" % self.trade_day
            self.log("Replay of %s finished" % self.trade_day)

    # ---- day / contracts / state ----
    def _index_bars(self, d):
        return self.dc.intraday(self.idx[0], self.idx[3], "INDEX", 1, self._dt(d, dtime(9, 15)), self._dt(d, dtime(15, 31)))

    def _resolve_day(self):
        now = self.now()
        today = now.date()
        forced = str(self.cfg.get("day") or "").strip()
        if forced:
            self.trade_day = datetime.strptime(forced, "%Y-%m-%d").date()
        elif today.weekday() < 5 and now.time() < dtime(9, 15):
            self.trade_day = today
        else:
            self.trade_day = None
            for k in range(10):
                d = today - timedelta(days=k)
                if d.weekday() >= 5:
                    continue
                if self._index_bars(d):
                    self.trade_day = d
                    break
            if self.trade_day is None:
                raise RuntimeError("No index candle data found for the last 10 days")
        self.live_day = self.mode != "REPLAY" and self.trade_day == today and self.now().time() < dtime(15, 30)
        self.log("Trade day %s (%s)" % (self.trade_day, "LIVE day" if self.live_day else "replay only"))
        if self.live_day and self.now() < self._dt(self.trade_day, self.t_lock):
            self._wait_until(self._dt(self.trade_day, self.t_lock), "Waiting for market open / ATM lock")

    def _state_path(self):
        return os.path.join(self.state_dir, "vb_fyers_state_%s.json" % self.trade_day.strftime("%Y%m%d"))

    def _read_state(self):
        try:
            with open(self._state_path(), "r", encoding="utf-8") as f:
                st = json.load(f)
            return st if st.get("day_date") == str(self.trade_day) else None
        except Exception:
            return None

    def _save_state(self):
        try:
            with self.lock:
                st = {"day_date": str(self.trade_day), "spot": self.spot, "atm": self.atm,
                      "expiry_selection": self.cfg.get("expiry_selection", "Near Expiry"),
                      "legs": {n: {k: v for k, v in l.items() if k in ("name", "sec_id", "data_symbol", "symbol", "expiry", "strike", "lot", "at_symbol")}
                               for n, l in self.legs.items()},
                      "trades": json.loads(json.dumps(self.trades, default=str)), "day": json.loads(json.dumps(self.day))}
            with open(self._state_path(), "w", encoding="utf-8") as f:
                json.dump(st, f, indent=1)
        except Exception as e:
            self._throttled("save", "State save failed: %s" % e)

    def _lock_contracts(self):
        st = self._read_state()
        root, exch = self.idx[1], self.idx[2]
        if st and st.get("legs") and st.get("expiry_selection", "Near Expiry") == self.cfg.get("expiry_selection", "Near Expiry"):
            self.spot, self.atm = st["spot"], st["atm"]
            contracts = st["legs"]
            self.log("Restored locked ATM %s from saved state" % self.atm)
        else:
            self.status = "Locking ATM from the index open ..."
            spot = None
            for _ in range(60):
                self._check()
                b = self._index_bars(self.trade_day)
                if b:
                    spot = b[0]["c"]
                    break
                self._sleep(2)
            if spot is None:
                raise RuntimeError("Index opening candle not available")
            self.spot = spot
            rows = self.chain if self.chain is not None else load_options(root, exch, self.log)
            self.atm, contracts = select_contracts(rows, self.trade_day, spot, root, self.cfg.get("expiry_selection", "Near Expiry"))
            self.log("Index %.2f -> ATM %s locked: %s | %s" % (spot, self.atm, contracts["CE"]["at_symbol"], contracts["PE"]["at_symbol"]))
        lot_cfg = int(self.cfg["lot_size"])
        for n in CHARTS:
            ct = dict(contracts[n])
            ct.setdefault("data_symbol", ct.get("sec_id", ""))
            ct["lot"] = lot_cfg or int(ct.get("lot") or 0) or 65
            ct.update({"raw": [], "bars": [], "recs": [], "last_t": None, "ltp": None, "ltp_ts": 0.0, "info": {}})
            self.legs[n] = ct
        self.qty = int(self.cfg["lots"]) * self.legs["CE"]["lot"]
        self.log("Qty per trade: %d lot(s) x %d = %d" % (int(self.cfg["lots"]), self.legs["CE"]["lot"], self.qty))

    def _load_state_trades(self):
        st = self._read_state()
        if not st:
            return
        self.trades = list(st.get("trades", []))
        d = st.get("day") or {}
        self.day.update({"pnl": d.get("pnl", 0.0), "halted": d.get("halted", False)})
        self.day["count"].update(d.get("count") or {})
        if self.trades:
            self.log("Restored %d placed trade(s) from saved state" % len(self.trades))

    def _reconcile_start(self):
        open_live = [t for t in self.trades if t["status"] == "OPEN" and t["source"] == "LIVE"]
        if not open_live:
            return
        net = self.at.positions_net()
        for t in open_live:
            n = net.get(t["at_symbol"], 0)
            if n == 0:
                self._finalize(t, "Found flat at start-up (exit price unknown)", None, "RECONCILE")
            else:
                self.log("Start-up: resuming supervision of %s (broker net %d)" % (t["at_symbol"], n))
                t["qty"] = abs(n)
                if t.get("target_order_id"):
                    snap = self.at.order_snapshot(t["target_order_id"])
                    if snap["status"] in ("CANCELLED", "REJECTED", "UNKNOWN"):
                        t["target_order_id"], t["soft_target"] = None, True
                if t.get("stop_order_id"):
                    snap = self.at.order_snapshot(t["stop_order_id"])
                    if snap["status"] in ("CANCELLED", "REJECTED", "UNKNOWN"):
                        t["stop_order_id"] = None
                        self.log("CRITICAL: saved broker stop is not active for %s; app-managed fallback only" % t["at_symbol"])

    # ---- candles / signals ----
    def _ref_now(self):
        return self.now() if self.live_day else self._dt(self.trade_day, dtime(15, 35))

    def _fetch_raw(self, leg):
        frm = self._dt(self.trade_day, dtime(9, 15))
        to = self._dt(self.trade_day, dtime(15, 31))
        return self.dc.intraday(leg.get("data_symbol") or leg["sec_id"], self.idx[4], "OPTIDX", 1, frm, to)

    def _install_machines(self, machines):
        """Seed the live state machines from the replay of the day, then align them with the trades really placed."""
        self.mach = machines
        for ch in CHARTS:
            m = machines[ch]
            m._filled_s = None
            real = next((t for t in self.trades if t["status"] == "OPEN" and t["leg"] == ch), None)
            if real:
                mp = real.get("mpos")
                m.pos = dict(mp) if mp else {"sign": real["sign"], "side": "L" if real["sign"] == 1 else "S", "avg": float(real["entry_px"]),
                                             "sl": float(real["sl"]), "tp": float(real["tp"]) if real.get("tp") is not None else None,
                                             "peak": float(real["entry_px"]), "trail_active": bool(real.get("trail_active")),
                                             "trig": real.get("trig") or self.P["sl_trigger"]}
                m.pend = {"L": None, "S": None}
                self.log("Resumed %s position state: stop %.2f" % (ch, m.pos["sl"]))
            else:
                if m.pos:
                    m.position_closed()          # the replay's hypothetical trade was not placed by this app
                for s in ("L", "S"):
                    p = m.pend[s]
                    if p:
                        self.log("%s pending %s stop-entry from the replay: trigger %.2f (valid till %d more bar(s))" % (
                            ch, "BUY" if s == "L" else "SELL", p["entry"], max(0, self.P["valid_bars"] - (m.bar_no - p["bar"]))))

    def _recompute(self, prime=False):
        now = self._ref_now()
        recs_by, new_items = {}, []
        for side in CHARTS:
            leg = self.legs[side]
            try:
                raw = self._fetch_raw(leg)
            except Exception as e:
                self._throttled("raw" + side, "Candle refresh failed for %s: %s" % (side, e))
                raw = []
            if raw:
                leg["raw"] = raw
            bars = resample_bars(leg["raw"], self.TF, now)
            recs = compute_records(bars, self.P)
            recs_by[side] = recs
            lt = leg["last_t"]
            for r in recs:
                if r["t"].date() == self.trade_day and (lt is None or r["t"] > lt):
                    new_items.append((r["t"], 0 if side == "CE" else 1, side, r))
            with self.lock:
                leg["bars"], leg["recs"] = bars, recs
                today = [r for r in recs if r["t"].date() == self.trade_day]
                if today:
                    r = today[-1]
                    leg["info"] = {"close": r["c"], "vwap": r["vwap"], "upper": r["upper"], "lower": r["lower"], "t": r["t"]}
        trades, events, machines = simulate_day(recs_by, self.P, self.qty, self.trade_day, final=not self.live_day)
        if self.mach is None and self.live_day:
            self._install_machines(machines)
        for t, _o, side, r in sorted(new_items, key=lambda x: (x[0], x[1])):
            self.legs[side]["last_t"] = r["t"]
            if not prime and self.live_day and self.mach is not None:
                try:
                    self._on_bar(side, r)
                except Exception as e:
                    self.log("Bar handling error on %s: %s" % (side, e))
                    self.log(traceback.format_exc())
        last_price = {s: self.legs[s]["ltp"] or (self.legs[s]["raw"][-1]["c"] if self.legs[s]["raw"] else 0.0) for s in CHARTS}
        for tr in trades:
            if tr["status"] == "OPEN":
                tr["pnl"] = tr["sign"] * (last_price[tr["chart"]] - tr["entry"]) * tr["qty"]
        with self.lock:
            self.replay = trades
            self.signals = events

    # ---- live loop ----
    def _live_loop(self):
        self.status = "LIVE %s | %s | %s | ATM %s" % (self.mode, self.cfg["trade_mode"], self.cfg.get("expiry_selection", "Near Expiry"), self.atm)
        last_q = last_c = last_p = 0.0
        errs = 0
        close_dt = self._dt(self.trade_day, dtime(15, 30))
        while True:
            self._check()
            now = self.now()
            ts = now.timestamp()
            try:
                # The quote poller pauses while an entry thread is working, so the two never fight over
                # FYERS market-data rate limits.
                if ts - last_q >= 1.2 and not self._busy:
                    last_q = ts
                    self._poll_quotes(now)
                if ts - last_c >= max(3, int(self.cfg["refresh_sec"])):
                    last_c = ts
                    self._recompute(False)
                self._manage(now)
                if ts - last_p >= 20:
                    last_p = ts
                    self._refresh_positions()
                errs = 0
            except StopRun:
                raise
            except Exception as e:
                errs += 1
                self._throttled("loop", "Loop error (%d): %s" % (errs, e), 5)
                if errs >= 40:
                    raise
                self._sleep(2)
            if now >= close_dt + timedelta(seconds=40):
                break
            self._sleep(0.5)
        self._refresh_positions()
        self.status = "Market closed - day complete"
        self.log("Market closed. Day complete.")

    def _poll_quotes(self, now):
        ids = [self.legs[s].get("data_symbol") or self.legs[s]["sec_id"] for s in CHARTS]
        q = self.dc.quotes(ids, self.idx[4])
        for s in CHARTS:
            v = q.get(str(self.legs[s].get("data_symbol") or self.legs[s]["sec_id"]))
            if v:
                with self.lock:
                    self.legs[s]["ltp"], self.legs[s]["ltp_ts"] = v, now.timestamp()

    # ---- gates ----
    def _limits(self, ch, s, px, at_fill):
        P = self.P
        if self.alert:
            return "unresolved alert: %s" % self.alert
        if self.day.get("halted"):
            return "daily loss limit reached"
        if self.now().time() >= self.t_force:
            return "after force-exit time"
        if P["use_max_trades"]:
            used = self.day["count"][ch] if P["scope"] == "PER CHART" else sum(self.day["count"].values())
            if used >= P["max_trades"]:
                return "max trades per day reached"
        other = "PE" if ch == "CE" else "CE"
        busy = sum(1 for t in self.trades if t["status"] == "OPEN")
        if not at_fill and self.mach is not None and (self.mach[other].pend["L"] or self.mach[other].pend["S"]):
            busy += 1
        if busy >= P["max_open"]:
            return "max open positions reached"
        if s == "L":
            if px > P["ref_premium"]:
                return "premium %.2f above ceiling %.2f" % (px, P["ref_premium"])
            if self.qty * px > P["max_capital"]:
                return "capital cap exceeded"
        return None

    def _allow(self, ch, s, ent):
        return self._limits(ch, s, ent, False)

    # ---- completed candles -> state machine ----
    def _open_trade_of(self, ch):
        return next((t for t in self.trades if t["status"] == "OPEN" and t["leg"] == ch), None)

    def _sync_pos(self, tr, m):
        mp = m.pos
        if not mp or tr["status"] != "OPEN":
            return
        if abs(float(mp["sl"]) - float(tr["sl"])) > 1e-9:
            self.log("PROFIT LOCK / TRAIL %s: stop %.2f -> %.2f (best price %.2f)" % (tr["at_symbol"], tr["sl"], mp["sl"], mp["peak"]))
            tr["sl"] = float(mp["sl"])
            tr["sl_from"] = self.now().replace(second=0, microsecond=0).isoformat()
        tr["trail_active"], tr["trig"], tr["mpos"] = bool(mp["trail_active"]), mp["trig"], dict(mp)
        self._save_state()

    def _on_bar(self, side, rec):
        m = self.mach[side]
        acts = m.on_close(rec, self._allow)
        tr = self._open_trade_of(side)
        if tr:
            self._sync_pos(tr, m)
        for a in acts:
            word = "BUY" if a[1] == "L" else "SELL"
            if a[0] == "order":
                p = a[2]
                self.log("%s %s SIGNAL on %s (%s): candle H %.2f / L %.2f | pullback retest %.2f | entry on %s %.2f | SL %.2f | target %s | valid %d bars" % (
                    self.mode, word, side, rec["t"].strftime("%H:%M"), p["signal_high"], p["signal_low"], p["pullback_band"],
                    "HIGH BREAK" if a[1] == "L" else "LOW BREAK", p["entry"], p["sl"], f2(p["tp"]), self.P["valid_bars"]))
            elif a[0] == "cancel":
                self.log("%s %s pending order cancelled: %s" % (side, word, a[2]))
            elif a[0] == "blocked":
                self._throttled("blk%s%s" % (side, a[1]), "%s %s setup on %s skipped: %s" % (self.mode, word, side, a[2]), 60)
            elif a[0] == "close" and tr and tr["status"] == "OPEN":
                self.log("STOP: %s completed %d-minute candle %s closed beyond the stop (close %.2f, stop %.2f)" % (
                    tr["at_symbol"], self.TF, rec["t"].strftime("%H:%M"), rec["c"], tr["sl"]))
                self._exit_trade(tr, a[1], self.legs[side]["ltp"] or rec["c"])

    # ---- stop-entry trigger ----
    def _check_pending(self, now):
        if self._busy or self.mach is None or self.day.get("halted") or self.alert:
            return
        if now.time() >= self.t_force:
            return
        for ch in CHARTS:
            m = self.mach[ch]
            if m.pos is not None:
                continue
            ltp = self.legs[ch]["ltp"]
            if not ltp:
                continue
            for s in ("L", "S"):
                p = m.pend[s]
                if not p or time.time() < p.get("retry_at", 0):
                    continue
                if not ((ltp >= p["entry"]) if s == "L" else (ltp <= p["entry"])):
                    continue
                why = self._limits(ch, s, ltp, True)
                if why:
                    self.log("%s %s stop-entry triggered at %.2f but skipped: %s" % (ch, "BUY" if s == "L" else "SELL", ltp, why))
                    m.pend[s] = None
                    continue
                self.log("%s %s STOP-ENTRY TRIGGERED: LTP %.2f crossed %.2f" % (ch, "BUY" if s == "L" else "SELL", ltp, p["entry"]))
                self._busy = True
                if self.async_entry:
                    threading.Thread(target=self._entry_job, args=(ch, s, dict(p, trigger_ltp=float(ltp))), daemon=True).start()
                else:
                    self._entry_job(ch, s, dict(p, trigger_ltp=float(ltp)))
                return

    def _entry_job(self, ch, s, p):
        try:
            leg = self.legs[ch]
            sign = 1 if s == "L" else -1
            ttype = "BUY" if sign == 1 else "SELL"
            qty = self.qty
            if self.mode == "PAPER":
                ref = leg["ltp"] or p["entry"]
                slip = float(self.cfg["slippage"])
                avg = ref + slip if sign == 1 else ref - slip
                filled, ids = qty, ["PAPER"]
            else:
                buf = float(self.cfg["entry_buffer"])
                # Price cap is measured from the price that actually TRIGGERED the stop-entry (like the PRO ORB app, where the
                # cap is measured from the signal price), so a fast break through the trigger level still gets filled.
                ref_px = float(p.get("trigger_ltp") or p["entry"])
                ceil_ = (max(p["entry"], ref_px) + buf) if sign == 1 else None
                floor_ = (min(p["entry"], ref_px) - buf) if sign == -1 else None
                try:
                    r = execute_entry(self.dc, self.at, self.cfg, self.log, ttype, self.idx[2], leg["at_symbol"], leg.get("data_symbol") or leg["sec_id"],
                                      self.idx[4], qty,
                                      max_capital=self.P["max_capital"] if sign == 1 else None,
                                      max_premium=self.P["ref_premium"] if sign == 1 else None,
                                      max_price=ceil_, min_price=floor_)
                except QuoteError as e:
                    # Failed BEFORE any order was sent -> nothing is uncertain. Keep the stop-entry pending and retry
                    # shortly while it is still valid. No alert, no day lock.
                    live_p = self.mach[ch].pend[s]
                    if live_p is not None:
                        live_p["quote_fails"] = live_p.get("quote_fails", 0) + 1
                        live_p["retry_at"] = time.time() + 2
                    self.log("%s: quote unavailable before order placement (try %d) - no order sent, will retry while valid: %s" % (
                        ch, live_p.get("quote_fails", 1) if live_p else 1, str(e)[:150]))
                    return
                except Exception as e:
                    if "Premium filter" in str(e) or "Capital guard" in str(e):
                        self.log("%s: %s" % (ch, e))
                        self.mach[ch].pend[s] = None
                    else:
                        self.alert = "Entry for %s ended uncertain: %s" % (leg["at_symbol"], e)
                        self.log("CRITICAL: %s" % self.alert)
                    return
                if r["filled"] <= 0:
                    live_p = self.mach[ch].pend[s]
                    if live_p is not None:
                        live_p["attempts"] = live_p.get("attempts", 0) + 1
                        if live_p["attempts"] >= 2:
                            self.log("%s: no confirmed fill after 2 attempts; the pending order is dropped" % ch)
                            self.mach[ch].pend[s] = None
                        else:
                            live_p["retry_at"] = time.time() + 15
                            self.log("%s: no confirmed fill; will retry while the order is still valid" % ch)
                    return
                avg, filled, ids = r["average"], r["filled"], r["order_ids"]
            self._open_trade(ch, s, p, ttype, avg, filled, ids)
        except Exception as e:
            self.log("Entry job error: %s" % e)
            self.log(traceback.format_exc())
        finally:
            self._busy = False

    def _open_trade(self, ch, s, p, ttype, avg, qty, ids):
        leg = self.legs[ch]
        sign = 1 if s == "L" else -1
        m = self.mach[ch]
        with self.lock:
            m.pend[s] = dict(p)
            m.on_fill(s, avg)
            mp = m.pos
            tr = {"id": len(self.trades) + 1, "leg": ch, "symbol": leg["at_symbol"], "at_symbol": leg["at_symbol"],
                  "side": ttype, "sign": sign, "qty": int(qty), "entry_time": fmt_dt(self.now()), "entry_px": float(avg),
                  "sl": float(mp["sl"]), "tp": float(mp["tp"]) if mp.get("tp") is not None else None, "trig": mp["trig"], "trail_active": False,
                  "sl_from": self.now().replace(second=0, microsecond=0).isoformat(), "setup_bar": p["t"].isoformat(),
                  "exit_time": "", "exit_px": None, "reason": "", "pnl": None, "source": self.mode, "status": "OPEN",
                  "entry_order": ",".join(ids), "target_order_id": None, "stop_order_id": None,
                  "soft_target": False, "exits": [], "exiting": False,
                  "target_booked": 0, "stop_booked": 0, "note": "", "mpos": dict(mp)}
            self.trades.append(tr)
            self.day["count"][ch] += 1
        self.log(">>> %s ENTRY %s %s qty %d @ %.2f | SL %.2f | target %s" % (self.mode, ttype, leg["at_symbol"], qty, avg, tr["sl"], f2(tr["tp"])))
        bad = (tr["sl"] >= avg) if sign == 1 else (tr["sl"] <= avg)
        if tr["tp"] is not None and ((sign == 1 and tr["tp"] <= avg) or (sign == -1 and tr["tp"] >= avg)):
            tr["tp"] = None
            tr["note"] = "Target was already behind the fill price; no target"
        if bad:
            tr["note"] = "Stop was already beyond the entry price"
            self._exit_trade(tr, "Stop already beyond entry price", avg)
        elif self.mode == "LIVE":
            exit_type = "SELL" if sign == 1 else "BUY"
            # A broker-held SL-L is installed only for Touch-based initial stops. Close-based
            # stops intentionally remain app-managed because an exchange stop triggers intrabar.
            if tr.get("trig", "Touch") == "Touch" and tr["sl"] is not None:
                try:
                    slip = max(float(self.cfg.get("max_slip", 2.0)), float(self.tick))
                    trigger = round_tick(tr["sl"], self.tick)
                    limit_px = round_tick(trigger - slip if sign == 1 else trigger + slip, self.tick)
                    tr["stop_order_id"] = self.at.place_stoploss_limit(
                        exit_type, self.idx[2], leg["at_symbol"], qty, limit_px, trigger)
                    self.log("BROKER STOP-LIMIT PLACED %s qty %d trigger %.2f limit %.2f id=%s" %
                             (exit_type, qty, trigger, limit_px, tr["stop_order_id"]))
                except Exception as e:
                    tr["note"] = "CRITICAL: broker protective stop failed (%s)" % e
                    self.log("CRITICAL: %s; attempting immediate square-off" % tr["note"])
                    self._exit_trade(tr, "BROKER STOP PLACEMENT FAILED", avg)
                    return
            else:
                self.log("INFO: broker stop not placed because stop trigger is Close-based; app close-stop remains active")
            if tr["tp"] is not None:
                try:
                    tr["target_order_id"] = self.at.place_limit(exit_type, self.idx[2], leg["at_symbol"], qty, round_tick(tr["tp"], self.tick))
                    self.log("TARGET LIMIT PLACED %s qty %d @ %.2f id=%s" % (exit_type, qty, tr["tp"], tr["target_order_id"]))
                except Exception as e:
                    tr["soft_target"] = True
                    tr["note"] = "Broker target failed (%s); target is app-managed" % e
                    self.log("WARNING: broker target failed: %s - target will be app-managed" % e)
        elif tr["tp"] is not None:
            tr["soft_target"] = True
        self._save_state()

    # ---- position management ----
    def _orders(self, now):
        if now.timestamp() - self._ord_ts >= 4.0:
            self._orders_cache = self.at.orders_by_id()
            self._ord_ts = now.timestamp()
        return self._orders_cache

    def _manage(self, now):
        self._check_pending(now)
        for tr in list(self.trades):
            if tr["status"] != "OPEN":
                continue
            leg = self.legs[tr["leg"]]
            try:
                if tr["exiting"]:
                    self._exit_live(tr)
                    continue
                ltp, sg, sl = leg["ltp"], tr["sign"], tr["sl"]
                if tr["source"] == "LIVE" and tr.get("stop_order_id"):
                    ss = self._orders(now).get(str(tr["stop_order_id"]))
                    if ss and (ss["filled"] > int(tr.get("stop_booked", 0)) or ss["status"] == "COMPLETE"):
                        self.log("BROKER STOP ORDER FILLED/EXECUTING %s: %s" % (tr["at_symbol"], ss["status"]))
                        tr["exiting"], tr["exit_reason"], tr["exit_hint"] = True, "STOP LOSS (broker SL-L filled)", float(ss.get("average") or sl)
                        self._exit_live(tr)
                        continue
                    if ss and ss["status"] in ("CANCELLED", "REJECTED"):
                        tr["stop_order_id"] = None
                        self.log("CRITICAL: broker stop order %s for %s; app-managed stop fallback is active" % (ss["status"], tr["at_symbol"]))
                if tr["source"] == "LIVE" and tr.get("target_order_id"):
                    snap = self._orders(now).get(str(tr["target_order_id"]))
                    if snap and snap["filled"] > int(tr.get("target_booked", 0)):
                        self._on_target_fill(tr, snap)
                        continue
                    if snap and snap["status"] in ("CANCELLED", "REJECTED"):
                        tr["target_order_id"], tr["soft_target"] = None, True
                        self.log("WARNING: target order %s; the target is now app-managed" % snap["status"])
                elif tr.get("soft_target") and tr["tp"] is not None and ltp:
                    if (sg == 1 and ltp >= tr["tp"]) or (sg == -1 and ltp <= tr["tp"]):
                        self._exit_trade(tr, "TARGET", tr["tp"])
                        continue
                if tr.get("trig", "Touch") == "Touch" and sl is not None:
                    why = "TRAILING STOP" if tr.get("trail_active") else "STOP LOSS"
                    if ltp and ((sg == 1 and ltp <= sl) or (sg == -1 and ltp >= sl)):
                        self.log("STOP: %s LTP %.2f touched the stop %.2f" % (tr["at_symbol"], ltp, sl))
                        self._exit_trade(tr, why + " (LTP touch)", ltp)
                        continue
                    since = max(tr.get("sl_from") or "", "")
                    hit = None
                    for c in reversed(leg["raw"]):
                        if c["t"].isoformat() <= since:
                            break
                        if (sg == 1 and c["l"] <= sl) or (sg == -1 and c["h"] >= sl):
                            hit = c
                            break
                    if hit is not None:
                        self.log("STOP: %s 1-minute candle %s touched the stop %.2f" % (tr["at_symbol"], hit["t"].strftime("%H:%M"), sl))
                        self._exit_trade(tr, why + " (1m touch)", sl)
                        continue
                if now.time() >= self.t_force:
                    self._exit_trade(tr, "FORCE EXIT %s" % self.t_force.strftime("%H:%M"), ltp)
            except StopRun:
                raise
            except Exception as e:
                self._throttled("mg%d" % tr["id"], "Position supervision error on %s: %s" % (tr["at_symbol"], e), 10)

    def _exit_trade(self, tr, reason, hint):
        leg = self.legs[tr["leg"]]
        px = hint or leg["ltp"] or tr["entry_px"]
        if tr["source"] == "PAPER":
            slip = float(self.cfg["slippage"])
            px = px - slip if tr["sign"] == 1 else px + slip
            self._finalize(tr, reason, px, "PAPER")
            return
        tr["exiting"], tr["exit_reason"], tr["exit_hint"] = True, reason, float(px)
        self._exit_live(tr)

    def _on_target_fill(self, tr, snap):
        delta = snap["filled"] - int(tr.get("target_booked", 0))
        if delta > 0 and snap["average"] > 0:
            tr["exits"].append([delta, snap["average"]])
            tr["target_booked"] = snap["filled"]
        # Cancel/reconcile the protective stop before considering the trade closed.
        tr["exiting"], tr["exit_reason"], tr["exit_hint"] = True, "TARGET (broker LIMIT filled)", float(snap.get("average") or tr["tp"] or tr["entry_px"])
        self._exit_live(tr)

    def _exit_live(self, tr):
        # Reconcile BOTH resting exit orders. This is an OCO-like app workflow, not a
        # guaranteed exchange-native OCO: cancel the sibling immediately after either fills.
        for oid_key, booked_key, label in (("target_order_id", "target_booked", "target"),
                                           ("stop_order_id", "stop_booked", "stop")):
            oid = tr.get(oid_key)
            if not oid:
                continue
            try:
                snap = cancel_and_reconcile(self.at, oid)
            except Exception as e:
                self.log("CRITICAL: cannot confirm %s order cancellation/reconciliation (%s). Check broker order book manually." % (label, e))
                return
            booked = int(tr.get(booked_key, 0))
            if snap["filled"] > booked and snap["average"] > 0:
                tr["exits"].append([snap["filled"] - booked, snap["average"]])
                tr[booked_key] = snap["filled"]
            tr[oid_key] = None
        done = sum(int(q) for q, _ in tr["exits"])
        net = self.at.positions_net().get(tr["at_symbol"], 0)
        if net == 0:
            self._finalize(tr, tr.get("exit_reason", "Exited"), tr.get("exit_hint"), "BROKER" if done else "ESTIMATE")
            return
        # Any residual (including a race/overfill between target and stop) is flattened
        # before marking the trade closed; never leave a reversed net position behind.
        if time.time() - tr.get("sq_ts", 0) > 15:
            tr["sq_ts"] = time.time()
            try:
                self.log("Square-off residual %s net %d: %s" % (tr["at_symbol"], net, self.at.square_off(self.idx[2], tr["at_symbol"])))
            except Exception as e:
                tr["sq_ts"] = 0
                self.log("CRITICAL: square-off failed for %s: %s - retrying; CLOSE MANUALLY if this repeats" % (tr["at_symbol"], e))

    def _finalize(self, tr, reason, price, source):
        # Calculate P&L only on the original position size. If target and stop race,
        # any excess reversal is flattened separately by _exit_live and is not counted twice.
        remaining = int(tr["qty"])
        done = 0
        val = 0.0
        for q, p in tr["exits"]:
            use = min(remaining, int(q))
            if use > 0:
                val += use * float(p)
                done += use
                remaining -= use
        if remaining > 0 and price:
            val += remaining * float(price)
            done += remaining
            remaining = 0
        px = (val / done) if done else None
        tr.update(status="CLOSED", exit_time=fmt_dt(self.now()), exit_px=px, reason=reason, exiting=False)
        if self.mach is not None:
            with self.lock:
                self.mach[tr["leg"]].position_closed()
        if px is not None:
            tr["pnl"] = round(tr["sign"] * (px - tr["entry_px"]) * tr["qty"], 2)
            self.day["pnl"] = round(self.day["pnl"] + tr["pnl"], 2)
            lim = abs(float(self.cfg["max_daily_loss"] or 0))
            if lim and self.day["pnl"] <= -lim:
                self.day["halted"] = True
                self.log("DAILY LOSS LIMIT hit (Rs %+.0f); no new entries today" % self.day["pnl"])
        self.log("<<< %s CLOSED %s: %s | exit %s (%s) | P&L %s | day P&L %+.2f" % (
            tr["source"], tr["at_symbol"], reason, f2(px) or "n/a", source, f2(tr["pnl"]) or "n/a", self.day["pnl"]))
        self._save_state()

    def square_off(self, ids=None, reason="MANUAL SQUARE-OFF"):
        n = 0
        for tr in list(self.trades):
            if tr["status"] != "OPEN" or (ids is not None and tr["id"] not in ids):
                continue
            try:
                self._exit_trade(tr, reason, self.legs[tr["leg"]]["ltp"])
                n += 1
            except Exception as e:
                self.log("Square-off failed for #%d: %s" % (tr["id"], e))
        return n

    def has_open(self):
        return any(t["status"] == "OPEN" and t["source"] == "LIVE" for t in self.trades)

    def _refresh_positions(self):
        if self.at is None:
            return
        try:
            rows = self.at.positions_rows()
            with self.lock:
                self.pos_rows, self.pos_msg = rows, ""
        except Exception as e:
            self.pos_msg = "AutoTrader: %s" % e

    def refresh_positions_now(self):
        self._refresh_positions()

    # ---- UI snapshot ----
    def _state_text(self, ch):
        if self.mach is None:
            return "replay"
        m = self.mach[ch]
        if m.pos:
            return "IN %s | stop %.2f%s | target %s" % ("BUY" if m.pos["sign"] == 1 else "SELL", m.pos["sl"],
                                                       " (trailing)" if m.pos["trail_active"] else "", f2(m.pos["tp"]))
        parts = []
        for s, w in (("L", "BUY"), ("S", "SELL")):
            p = m.pend[s]
            if p:
                parts.append("PENDING %s stop-entry %.2f (SL %.2f, TP %s)" % (w, p["entry"], p["sl"], f2(p["tp"])))
            elif m.armed[s]:
                parts.append("armed %s" % w)
        return " | ".join(parts) or "waiting for setup"

    def snapshot(self):
        with self.lock:
            legs = []
            for n, l in self.legs.items():
                legs.append({"name": n, "symbol": l["at_symbol"], "ltp": l["ltp"], "info": dict(l["info"]), "state": self._state_text(n)})
            trades = [dict(t) for t in self.trades]
            pnl_closed = sum(t["pnl"] for t in trades if t["status"] == "CLOSED" and t["pnl"] is not None)
            pnl_open = 0.0
            for t in trades:
                if t["status"] == "OPEN":
                    ltp = self.legs[t["leg"]]["ltp"]
                    if ltp:
                        pnl_open += t["sign"] * (ltp - t["entry_px"]) * t["qty"]
            return {"status": self.status, "trade_day": self.trade_day, "spot": self.spot, "atm": self.atm, "legs": legs,
                    "trades": trades, "replay": [dict(r) for r in self.replay], "signals": list(self.signals),
                    "pos": list(self.pos_rows), "pos_msg": self.pos_msg, "pnl_closed": pnl_closed, "pnl_open": pnl_open,
                    "day": {"pnl": self.day["pnl"], "count": dict(self.day["count"]), "halted": self.day["halted"]},
                    "qty": self.qty, "alert": self.alert}


# =============================================================================
# offline self-test (fake FYERS + fake AutoTrader, no network)
# =============================================================================
class FakeFYERS:
    def __init__(self, sim_now=None):
        self.sim_now = sim_now

    def profile(self):
        return {"fyersClientId": "TEST", "tokenValidity": "n/a"}

    @staticmethod
    def series(sec_id, d):
        rnd = random.Random("%s-%s" % (sec_id, d))
        idx = str(sec_id) in ("13", "25", "51") or "INDEX" in str(sec_id).upper()
        px = 25000.0 if idx else 130.0 + rnd.random() * 30
        vol = 2.0 if idx else 0.9
        t = datetime.combine(d, dtime(9, 15), tzinfo=IST)
        out = []
        trend = 0.0
        while t.time() < dtime(15, 30):
            if t.minute % 25 == 0:
                trend = rnd.choice([-1, 1]) * vol * 0.25
            o = px
            c = max(1.0, o + trend + rnd.gauss(0, vol))
            h = max(o, c) + abs(rnd.gauss(0, vol * 0.5))
            l = max(0.5, min(o, c) - abs(rnd.gauss(0, vol * 0.5)))
            out.append({"t": t, "o": o, "h": h, "l": l, "c": c, "v": 200 + rnd.random() * 800})
            px = c
            t += timedelta(minutes=1)
        return out

    def intraday(self, sec_id, segment, instrument, interval, frm, to):
        res, d = [], frm.date()
        now = self.sim_now() if self.sim_now else None
        while d <= to.date():
            if d.weekday() < 5:
                for b in self.series(sec_id, d):
                    if frm <= b["t"] <= to and (now is None or b["t"] <= now):
                        res.append(dict(b))
            d += timedelta(days=1)
        return res

    def _px(self, sec_id):
        now = self.sim_now()
        bars = [b for b in self.series(sec_id, now.date()) if b["t"] <= now]
        return bars[-1]["c"] if bars else 100.0

    def quote(self, sec_id, segment):
        p = self._px(sec_id)
        return {"bid": p - 0.05, "ask": p + 0.05, "ltp": p}

    def quotes(self, sec_ids, segment):
        return {str(s): self._px(s) for s in sec_ids}


class FakeAT:
    def __init__(self, fyers, secmap):
        self.fyers, self.secmap = fyers, secmap
        self.orders, self.pos, self.n = {}, {}, 0

    def _eval(self):
        for o in self.orders.values():
            if o["status"] == "OPEN":
                p = self.fyers._px(self.secmap[o["symbol"]])
                if o.get("order_type") == "STOP_LOSS":
                    hit = (o["side"] == "SELL" and p <= o["trigger"] and p >= o["price"]) or (o["side"] == "BUY" and p >= o["trigger"] and p <= o["price"])
                else:
                    hit = (o["side"] == "BUY" and p <= o["price"] + 1e-9) or (o["side"] == "SELL" and p >= o["price"] - 1e-9)
                if hit:
                    o.update(status="COMPLETE", filled=o["quantity"], pending=0, average=p)
                    self.pos[o["symbol"]] = self.pos.get(o["symbol"], 0) + (o["quantity"] if o["side"] == "BUY" else -o["quantity"])

    def place_limit(self, tt, ex, sym, qty, price):
        self.n += 1
        oid = "F%d" % self.n
        self.orders[oid] = {"id": oid, "symbol": sym, "side": tt, "status": "OPEN", "quantity": qty, "filled": 0, "pending": qty,
                            "average": 0.0, "price": float(price), "message": ""}
        self._eval()
        return oid

    def place_stoploss_limit(self, tt, ex, sym, qty, limit_price, trigger_price):
        self.n += 1
        oid = "F%d" % self.n
        self.orders[oid] = {"id": oid, "symbol": sym, "side": tt, "status": "OPEN", "quantity": qty, "filled": 0, "pending": qty,
                            "average": 0.0, "price": float(limit_price), "trigger": float(trigger_price), "order_type": "STOP_LOSS", "message": ""}
        self._eval()
        return oid

    def orders_by_id(self):
        self._eval()
        return {k: dict(v) for k, v in self.orders.items()}

    def order_snapshot(self, oid):
        return self.orders_by_id().get(str(oid)) or dict(UNKNOWN_ORDER)

    def cancel(self, oid):
        o = self.orders[str(oid)]
        if o["status"] == "OPEN":
            o["status"] = "CANCELLED"

    def modify_price(self, oid, price):
        self.orders[str(oid)]["price"] = float(price)

    def positions_net(self):
        self._eval()
        return dict(self.pos)

    def positions_rows(self):
        return [{"symbol": k, "cat": "NET/MIS", "net": v, "buy_avg": 0, "sell_avg": 0, "ltp": 0, "pnl": 0} for k, v in self.pos.items()]

    def square_off(self, ex, sym):
        self.pos[sym] = 0
        return "ok"


def _chain(d):
    exp = (d + timedelta(days=(1 - d.weekday()) % 7)).strftime("%Y-%m-%d")
    rows = []
    for k in range(-10, 11):
        for ot in ("CE", "PE"):
            rows.append({"sec_id": str(100000 + k * 10 + (1 if ot == "CE" else 2)), "expiry": exp, "strike": 25000.0 + k * 50,
                         "otype": ot, "lot": 65, "symbol": "NIFTY-X-%d-%s" % (25000 + k * 50, ot)})
    return rows


def selftest():
    import tempfile
    bad = 0  # Broker OAuth / market-data integration is tested separately; strategy replay remains offline.
    day = date(2026, 9, 1)

    def check(name, ok, info=""):
        nonlocal bad
        print("%-40s %s %s" % (name, "OK" if ok else "FAIL", info))
        bad += 0 if ok else 1

    def mk(i, o, h, l, c, upper=110., lower=100., vwap=105., rl=False, rs=False):
        t = datetime.combine(day, dtime(9, 15), tzinfo=IST) + timedelta(minutes=5 * i)
        return {"t": t, "m": t.hour * 60 + t.minute, "o": o, "h": h, "l": l, "c": c, "vwap": vwap, "upper": upper, "lower": lower,
                "rev_long": rl, "rev_short": rs}

    def run(recs, **over):
        P = build_params(dict(DEFAULTS, **over))
        tr, ev, _ = simulate_day({"CE": recs, "PE": []}, P, 65, day, True)
        return tr, ev

    d = lambda tr: [(t["action"], t["entry"], t["exit"], t["reason"], round(t["pnl"], 2)) for t in tr]
    # BUY: breakout above upper band, pullback reaches VWAP (not lower band),
    # bullish reversal forms inside the bands (does not need to close above upper),
    # then entry triggers only when the signal candle high breaks.
    base = [mk(0, 109, 113, 108, 111), mk(1, 111, 112, 104, 106),
            mk(2, 106, 115, 104.5, 109, rl=True), mk(3, 109, 116, 108, 113.5)]
    tr, ev = run(base + [mk(4, 113.5, 160, 113, 159)])
    check("long: fixed SL 20 / 2R target", len(tr) == 1 and tr[0]["entry"] == 115 and abs(tr[0]["sl0"] - 95) < 1e-9 and tr[0]["exit"] == 155 and tr[0]["reason"] == "TARGET", d(tr))
    check("BUY signal candle high/low recorded", any("signal candle O" in e["text"] and "H 115.00 L 104.50" in e["text"] for e in ev if e["kind"] == "SETUP"))
    check("BUY pullback only needs VWAP, not lower band", base[1]["l"] <= 105 and base[1]["l"] > 100 and any(e["kind"] == "SETUP" for e in ev))
    tr, _ = run(base + [mk(4, 113.5, 114, 94, 95)])
    check("long: fixed stop (touch)", len(tr) == 1 and tr[0]["exit"] == 95 and tr[0]["reason"] == "STOP LOSS", d(tr))
    tr, _ = run(base + [mk(4, 113.5, 151, 113, 150), mk(5, 150, 151, 140, 143), mk(6, 143, 144, 130, 132), mk(7, 132, 133, 129, 130)],
                r_mult=5.0, trail_activation=30.0, trail_distance=10.0)
    check("long: profit lock trail, close basis", len(tr) == 1 and "TRAILING STOP (candle close)" in tr[0]["reason"], d(tr))
    tr, _ = run(base + [mk(4, 113.5, 151, 113, 150), mk(5, 150, 151, 138, 145), mk(6, 145, 146, 130, 132)],
                r_mult=5.0, trail_activation=30.0, trail_distance=10.0, trail_trigger="Touch")
    check("long: trail touch basis (intrabar)", len(tr) == 1 and "TRAILING STOP" in tr[0]["reason"], d(tr))
    tr, ev = run(base[:2] + [mk(2, 109.5, 115, 108.5, 113, rl=True), mk(3, 113, 114, 112, 113),
                             mk(4, 113, 114, 112, 113), mk(5, 113, 114, 112, 113), mk(6, 113, 116, 112, 115)])
    check("stop-entry expires after 3 bars", len(tr) == 0 and any(e["kind"] == "CANCEL" for e in ev))
    # SELL mirror: breakout below lower band, pullback reaches VWAP (not upper band),
    # bearish reversal forms inside the bands, then breakdown of signal low triggers.
    sb = [mk(0, 101, 102, 97, 99), mk(1, 99, 106, 98, 104),
          mk(2, 104, 105, 96, 101, rs=True), mk(3, 101, 102, 96, 97), mk(4, 97, 98, 56, 57)]
    tr, _ = run(sb, trade_mode="Both")
    check("short side = mirror (SELL)", len(tr) == 1 and tr[0]["action"] == "SELL" and tr[0]["entry"] == 96 and tr[0]["exit"] == 56 and abs(tr[0]["pnl"] - 40 * 65) < 1e-6, d(tr))
    tr, _ = run(sb)
    check("Buy Only blocks the SELL side", len(tr) == 0)
    tr, _ = run([mk(0, 109, 113, 108, 111), mk(1, 111, 112, 109, 109.5, rl=True), mk(2, 109.5, 120, 109, 119)])
    check("no entries before 09:25", len(tr) == 0)
    tr, ev = run(base + [mk(4, 113.5, 160, 113, 159)], ref_premium=50.0)
    check("premium ceiling blocks BUY", len(tr) == 0 and any(e["kind"] == "BLOCKED" for e in ev))
    tr, _ = run(base + [mk(4, 113.5, 114, 112, 113)] + [mk(i, 113, 114, 112, 113) for i in range(5, 76)])
    check("force exit 15:15", len(tr) == 1 and tr[0]["reason"] == "FORCE EXIT" and tr[0]["exit_t"].strftime("%H:%M") == "15:15", d(tr))
    P0 = build_params(DEFAULTS)
    bars = [{"t": datetime.combine(day, dtime(9, 15), tzinfo=IST) + timedelta(minutes=5 * i), "o": 100 + i, "h": 102 + i, "l": 99 + i, "c": 101 + i, "v": 100.0} for i in range(4)]
    rr = compute_records(bars, P0)
    srcs = [(b["h"] + b["l"] + b["c"]) / 3 for b in bars]
    mean = sum(srcs) / 4
    sd = (sum((s - mean) ** 2 for s in srcs) / 4) ** .5
    check("VWAP + std-dev bands (ta.vwap maths)", abs(rr[-1]["vwap"] - mean) < 1e-9 and abs(rr[-1]["upper"] - (mean + sd)) < 1e-9 and abs(rr[-1]["lower"] - (mean - sd)) < 1e-9)

    # ---- replay on random fake data
    tmp = tempfile.mkdtemp()
    days = [x for x in (date(2026, 8, 3) + timedelta(days=k) for k in range(80)) if x.weekday() < 5]
    total = 0
    for label, over in (("Buy Only", {}), ("Both", {"trade_mode": "Both"}), ("no fixed SL (band)", {"use_fixed_sl": False})):
        n = 0
        for dd in days[:40]:
            cfg = dict(DEFAULTS, day=str(dd), **over)
            r = Runner(cfg, log_fn=lambda m: None, fyers=FakeFYERS(), chain=_chain(dd), state_dir=tmp,
                       now_fn=lambda: datetime(2026, 12, 31, 18, 0, tzinfo=IST), sleep_fn=lambda s: None)
            r.run()
            if r.status.startswith("ERROR"):
                print("ERROR", label, dd, r.status)
                bad += 1
                break
            for tr in r.replay:
                n += 1
                if tr["status"] == "CLOSED" and tr["exit_t"] < tr["entry_t"]:
                    bad += 1
                    print("exit before entry", tr)
            for ch in CHARTS:
                lt = [t for t in r.replay if t["chart"] == ch]
                for a, b in zip(lt, lt[1:]):
                    if a["exit_t"] is None or b["entry_t"] < a["exit_t"]:
                        bad += 1
                        print("overlap", a, b)
        total += n
        print("replay %-20s trades=%d" % (label, n))
    check("replay produced trades", total > 0)

    # ---- live simulation (fast clock, fake AutoTrader), LIVE and PAPER
    for mode in ("LIVE", "PAPER"):
        found = False
        for dd in days:
            clock = {"t": datetime.combine(dd, dtime(9, 10), tzinfo=IST)}

            def now_fn():
                return clock["t"]

            def sleep_fn(s):
                clock["t"] += timedelta(seconds=max(s, 0.5) * 30)

            fd = FakeFYERS(sim_now=now_fn)
            chain = _chain(dd)
            secmap = {"NIFTY_%s_%s_%d" % (datetime.strptime(x["expiry"], "%Y-%m-%d").strftime("%d-%b-%Y").upper(), x["otype"], int(x["strike"])): x["sec_id"] for x in chain}
            fat = FakeAT(fd, secmap)
            cfg = dict(DEFAULTS, mode=mode, trade_mode="Both", day="", limit_wait=1, ref_premium=500.0, max_capital=1e8,
                       max_open=2, entry_buffer=3.0, r_mult=3.0, trail_activation=15.0, trail_distance=8.0)
            r = Runner(cfg, log_fn=lambda m: None, fyers=fd, at=fat if mode == "LIVE" else None, chain=chain, now_fn=now_fn,
                       sleep_fn=sleep_fn, state_dir=tempfile.mkdtemp())
            r.async_entry = False
            r.run()
            if r.status.startswith("ERROR"):
                print("LIVE-SIM ERROR", dd, r.status)
                bad += 1
                break
            if r.trades:
                found = True
                snap = r.snapshot()
                print("live-sim %s %s: %d trades, %d fake orders, status=%s" % (mode, dd, len(r.trades), len(fat.orders), r.status))
                if mode == "LIVE":
                    sl_count = sum(1 for o in fat.orders.values() if o.get("order_type") == "STOP_LOSS")
                    check("LIVE places broker SL-L protective orders", sl_count > 0, "orders=%d" % sl_count)
                print_trades(snap)
                if any(t["status"] == "OPEN" for t in r.trades):
                    print("trade left OPEN at end of day")
                    bad += 1
                if mode == "LIVE" and {k: v for k, v in fat.pos.items() if v}:
                    print("broker not flat at end:", {k: v for k, v in fat.pos.items() if v})
                    bad += 1
                break
        if not found:
            print("live-sim %s: no trades on any test day (data dependent)" % mode)
            bad += 1
    print("SELFTEST", "PASSED" if bad == 0 else "FAILED (%d)" % bad)
    return bad == 0


# =============================================================================
# GUI
# =============================================================================
FIELDS = [
    ("Credentials", [
        ("fyers_app_id", "FYERS App ID", "entry"), ("fyers_app_secret", "FYERS App Secret", "pass"),
        ("fyers_redirect_uri", "FYERS Redirect URL", "entry"), ("fyers_auth_code", "FYERS auth_code (paste after login)", "pass"),
        ("fyers_access_token", "FYERS Access Token (today)", "pass"),
        ("at_api_key", "AutoTrader API key (execution)", "pass"), ("at_account", "AutoTrader account nickname", "entry"),
        ("remember", "Remember credentials in vwap_config.json (plain text)", "check")]),
    ("Trading", [
        ("index", "Index", ("combo", list(INDEXES))), ("mode", "Mode", ("combo", ["REPLAY", "PAPER", "LIVE"])),
        ("expiry_selection", "Option expiry", ("combo", ["Near Expiry", "Next Expiry"])),
        ("trade_mode", "Trade direction", ("combo", ["Buy Only", "Sell Only", "Both"])),
        ("timeframe", "Candle minutes", ("combo", ["1", "3", "5", "10", "15"])),
        ("lots", "Lots", "entry"), ("lot_size", "Lot size units (0 = auto)", "entry"),
        ("max_capital", "Max capital per BUY Rs", "entry"), ("ref_premium", "Max BUY premium Rs", "entry"),
        ("max_open", "Max open positions", "entry"), ("trade_ce", "Trade CE chart", "check"), ("trade_pe", "Trade PE chart", "check")]),
    ("Risk / Reward (option points)", [
        ("use_target_r", "Enable R-multiple target", "check"), ("r_mult", "Target = R multiple", "entry"), ("min_risk", "Min risk (points)", "entry"), ("max_risk", "Max risk (points, 0 = off)", "entry")]),
    ("Stop loss (option points)", [
        ("use_fixed_sl", "Enable fixed stop loss", "check"), ("fixed_sl_points", "Fixed stop loss points (20 / 30 ...)", "entry"),
        ("use_stop_basis", "Enable selected stop basis (if fixed is off)", "check"),
        ("sl_basis", "Stop loss basis", ("combo", ["Band", "VWAP", "Signal Candle"])),
        ("sl_trigger", "Initial stop trigger", ("combo", ["Touch", "Close"]))]),
    ("Profit lock + auto trail", [
        ("use_profit_trail", "Enable profit lock + auto trail", "check"),
        ("trail_activation", "Activate trail after profit (points)", "entry"), ("trail_distance", "Trailing distance (points)", "entry"),
        ("trail_trigger", "Trail trigger basis", ("combo", ["Close", "Touch"]))]),
    ("VWAP bands & setup", [
        ("band_mult", "Band multiplier (std dev)", "entry"), ("rev_type", "Reversal candle type", ("combo", REV_TYPES)),
        ("touch_lb", "Reversal valid within N bars after pullback retest", "entry"), ("valid_bars", "Entry trigger valid for N bars", "entry"),
        ("disarm_break", "Cancel setup if candle closes beyond invalidation band", "check")]),
    ("Trade control", [
        ("use_max_trades", "Enable max trades per day", "check"), ("max_trades", "Max trades per day", "entry"),
        ("limit_scope", "Trade limit counts", ("combo", ["TOTAL", "PER CHART"])),
        ("entry_start", "Entry window start (candle open)", "entry"), ("last_entry", "Entry window end (candle open <)", "entry"),
        ("force_exit", "Force exit", "entry")]),
    ("Entry execution", [
        ("entry_buffer", "Price cap: triggering LTP +/- x", "entry"), ("limit_wait", "LIMIT wait seconds", "entry"),
        ("max_slip", "Max slippage pts", "entry"), ("price_tick", "Price tick", "entry"),
        ("auto_reprice", "Auto reprice once", "check"), ("fallback", "Marketable-limit fallback (capped)", "check"),
        ("slippage", "PAPER slippage Rs/unit", "entry")]),
    ("Timing / safety", [
        ("lock_time", "ATM lock time", "entry"), ("refresh_sec", "Candle refresh seconds", "entry"),
        ("max_daily_loss", "Max daily loss Rs (0 = off)", "entry"), ("day", "Replay day YYYY-MM-DD (blank = today)", "entry")]),
]


class App:
    def __init__(self, root):
        self.root = root
        root.title("MAYANK VWAP BAND PULLBACK - ATM CE / PE auto trader")
        root.geometry("1400x880")
        self.cfg = load_cfg()
        self.vars, self.runner = {}, None
        self._new_log, self._sig = [], {}
        self._build()
        root.after(1000, self.tick)

    def log(self, msg):
        self._new_log.append("%s  %s" % (now_ist().strftime("%H:%M:%S"), msg))

    def _tree(self, parent, cols, widths, height=8):
        fr = ttk.Frame(parent)
        tv = ttk.Treeview(fr, columns=[c[0] for c in cols], show="headings", height=height, selectmode="extended")
        for (cid, title), w in zip(cols, widths):
            tv.heading(cid, text=title)
            tv.column(cid, width=w, anchor="center")
        sb = ttk.Scrollbar(fr, orient="vertical", command=tv.yview)
        tv.configure(yscrollcommand=sb.set)
        tv.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        for tag, col in (("win", "#0a7d2c"), ("loss", "#c62828"), ("open", "#1565c0"), ("replay", "#757575"), ("fail", "#e65100")):
            tv.tag_configure(tag, foreground=col)
        return fr, tv

    def _build(self):
        nb = ttk.Notebook(self.root)
        nb.pack(fill="both", expand=True)
        dash, sett, sig, pos, logt = (ttk.Frame(nb) for _ in range(5))
        for fr, name in ((dash, "Dashboard"), (sett, "Settings"), (sig, "Signals"), (pos, "AutoTrader Positions"), (logt, "Log")):
            nb.add(fr, text=name)
        top = ttk.Frame(dash)
        top.pack(fill="x", padx=8, pady=6)
        self.lbl_status = ttk.Label(top, text="Idle", font=("TkDefaultFont", 12, "bold"))
        self.lbl_status.pack(anchor="w")
        self.lbl_info = ttk.Label(top, text="")
        self.lbl_info.pack(anchor="w")
        self.lbl_pnl = ttk.Label(top, text="", font=("TkDefaultFont", 11, "bold"))
        self.lbl_pnl.pack(anchor="w")
        self.lbl_alert = ttk.Label(top, text="", foreground="#c62828")
        self.lbl_alert.pack(anchor="w")
        bar = ttk.Frame(dash)
        bar.pack(fill="x", padx=8, pady=2)
        for text, cmd, pad in (("START", self.on_start, 3), ("STOP", self.on_stop, 3), ("Square-off selected", self.on_sq_sel, 12),
                               ("Square-off ALL placed", self.on_sq_all, 3), ("Refresh positions", self.on_refresh_pos, 12)):
            ttk.Button(bar, text=text, command=cmd).pack(side="left", padx=pad)
        ttk.Label(dash, text="Locked ATM contracts / VWAP bands / setup state").pack(anchor="w", padx=8)
        f1, self.t_legs = self._tree(dash, [("leg", "Leg"), ("sym", "Contract"), ("ltp", "LTP"), ("close", "Last close"), ("vw", "VWAP"),
                                            ("up", "Upper band"), ("lo", "Lower band"), ("state", "State")],
                                     [45, 230, 70, 80, 75, 80, 80, 640], 3)
        f1.pack(fill="x", padx=8, pady=2)
        ttk.Label(dash, text="Placed trades (PAPER / LIVE placed by this app)").pack(anchor="w", padx=8)
        f2, self.t_trades = self._tree(dash, [("id", "#"), ("leg", "Leg"), ("sym", "Contract"), ("side", "Side"), ("qty", "Qty"), ("t", "Entry time"),
                                              ("px", "Entry px"), ("sl", "Stop / Trail SL"), ("tr", "Trail"), ("tp", "Target"), ("xt", "Exit time"),
                                              ("xp", "Exit px"), ("why", "Exit reason"), ("pnl", "P&L"), ("src", "Source"), ("st", "Status")],
                                       [28, 38, 210, 45, 45, 75, 70, 85, 55, 70, 75, 70, 220, 80, 55, 70], 6)
        f2.pack(fill="both", expand=True, padx=8, pady=2)
        self.lbl_note = ttk.Label(dash, text="", foreground="#e65100", wraplength=1350)
        self.lbl_note.pack(anchor="w", padx=8)
        ttk.Label(dash, text="Strategy replay of the day (reconstructed from candles - NOT placed by the app)").pack(anchor="w", padx=8)
        f3, self.t_replay = self._tree(dash, [("n", "#"), ("ch", "Chart"), ("act", "Action"), ("sig", "Setup bar"), ("in", "Entry"), ("en", "Entry px"),
                                              ("sl", "Stop / Trail SL"), ("trail", "Trail"), ("tp", "Target"), ("out", "Exit"), ("xp", "Exit px"),
                                              ("why", "Exit reason"), ("pnl", "P&L"), ("st", "Status")],
                                       [28, 50, 50, 70, 60, 75, 95, 55, 75, 60, 75, 240, 85, 65], 6)
        f3.pack(fill="both", expand=True, padx=8, pady=2)
        grid = ttk.Frame(sett)
        grid.pack(fill="both", expand=True, padx=8, pady=8)
        for idx, (title, items) in enumerate(FIELDS):
            lf = ttk.LabelFrame(grid, text=title)
            lf.grid(row=idx // 3, column=idx % 3, sticky="nsew", padx=5, pady=5)
            for r, (key, label, kind) in enumerate(items):
                d = DEFAULTS[key]
                if kind == "check":
                    var = tk.BooleanVar(value=bool(self.cfg.get(key, d)))
                    ttk.Checkbutton(lf, text=label, variable=var).grid(row=r, column=0, columnspan=2, sticky="w", padx=6, pady=1)
                else:
                    var = tk.StringVar(value=str(self.cfg.get(key, d)))
                    ttk.Label(lf, text=label).grid(row=r, column=0, sticky="w", padx=6, pady=1)
                    if isinstance(kind, tuple):
                        w = ttk.Combobox(lf, textvariable=var, values=kind[1], state="readonly", width=30)
                    else:
                        w = ttk.Entry(lf, textvariable=var, width=26, show="*" if kind == "pass" else "")
                    w.grid(row=r, column=1, sticky="w", padx=6, pady=1)
                self.vars[key] = var
        bb = ttk.Frame(sett)
        bb.pack(fill="x", padx=8, pady=4)
        ttk.Button(bb, text="Save settings", command=self.on_save).pack(side="left", padx=4)
        ttk.Button(bb, text="Open FYERS Login", command=self.on_fyers_login).pack(side="left", padx=4)
        ttk.Button(bb, text="Generate / check FYERS token", command=self.on_test_fyers).pack(side="left", padx=4)
        ttk.Button(bb, text="Test AutoTrader", command=self.on_test_at).pack(side="left", padx=4)
        ttk.Label(sett, wraplength=1300, text="Strategy runs on the locked ATM CE chart and ATM PE chart. BUY: close above upper band -> pullback reaches VWAP or deeper toward lower band (a close below lower band invalidates) -> bullish reversal candle inside the bands -> BUY only above signal candle HIGH. "
                  "SELL: close below lower band -> pullback reaches VWAP or deeper toward upper band (a close above upper band invalidates) -> bearish reversal candle inside the bands -> SELL only below signal candle LOW. Signal candle high/low are logged. SELL means option selling and needs margin. All stop / trail / target points are OPTION PREMIUM points. "
                  "The stop-entry trigger and profit-lock trail are app-managed: keep the app running while an order is pending or a position is open. "
                  "The initial Touch stop is placed at the broker as SL-L right after the entry fill. "
                  "Disable Enable R-multiple target to run without a fixed target.").pack(anchor="w", padx=10, pady=4)
        f4, self.t_sig = self._tree(sig, [("time", "Time"), ("leg", "Leg"), ("kind", "Event"), ("text", "Detail")], [140, 50, 90, 1000], 30)
        f4.pack(fill="both", expand=True, padx=8, pady=8)
        f5, self.t_pos = self._tree(pos, [("s", "Symbol"), ("c", "Category/Type"), ("n", "Net qty"), ("b", "Buy avg"), ("sa", "Sell avg"), ("l", "LTP"), ("p", "P&L")],
                                    [330, 130, 90, 90, 90, 90, 100], 20)
        f5.pack(fill="both", expand=True, padx=8, pady=8)
        self.lbl_pos = ttk.Label(pos, text="", foreground="#c62828")
        self.lbl_pos.pack(anchor="w", padx=8)
        self.txt = tk.Text(logt, wrap="none", height=30)
        sb = ttk.Scrollbar(logt, command=self.txt.yview)
        self.txt.configure(yscrollcommand=sb.set)
        self.txt.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.t_trades.bind("<<TreeviewSelect>>", self._show_note)

    def collect(self):
        cfg = dict(self.cfg)
        try:
            for key, var in self.vars.items():
                d, v = DEFAULTS[key], var.get()
                if isinstance(d, bool):
                    cfg[key] = bool(v)
                elif isinstance(d, int):
                    cfg[key] = int(float(v))
                elif isinstance(d, float):
                    cfg[key] = float(v)
                else:
                    cfg[key] = str(v).strip()
        except ValueError as e:
            messagebox.showerror("Settings", "Invalid number: %s" % e)
            return None
        return cfg

    def on_save(self):
        cfg = self.collect()
        if cfg:
            self.cfg = cfg
            save_cfg(cfg)
            self.log("Settings saved")

    def on_start(self):
        if self.runner and self.runner.is_alive():
            messagebox.showinfo("Running", "Already running. Press STOP first.")
            return
        cfg = self.collect()
        if cfg is None:
            return
        try:
            build_params(cfg)
        except Exception as e:
            messagebox.showerror("Settings", str(e))
            return
        if not cfg.get("fyers_app_id") or not cfg.get("fyers_access_token"):
            messagebox.showerror("Settings", "Complete FYERS login and generate today's access token first.")
            return
        if cfg["mode"] == "LIVE" and (not cfg.get("at_api_key") or not cfg.get("at_account")):
            messagebox.showerror("Settings", "LIVE execution requires AutoTrader API key and account nickname.")
            return
        self.cfg = cfg
        save_cfg(cfg)
        if cfg["mode"] == "LIVE":
            a = simpledialog.askstring("LIVE MODE", "LIVE mode places REAL orders through AutoTrader (%s). FYERS is used only for market data. Touch-based initial SL uses AutoTrader SL-L; Close stop/trailing/entry trigger remain app-managed. Keep app running.\nType LIVE to confirm:" % cfg["at_account"], parent=self.root)
            if (a or "").strip().upper() != "LIVE":
                return
        self._sig.clear()
        self.runner = Runner(cfg, self.log)
        self.runner.start()
        self.log("Started (%s, %s)" % (cfg["mode"], cfg["trade_mode"]))

    def _bg(self, fn, cb=None):
        def work():
            try:
                res, err = fn(), None
            except Exception as e:
                res, err = None, e
            if cb:
                self.root.after(0, lambda: cb(res, err))
        threading.Thread(target=work, daemon=True).start()

    def on_stop(self):
        if not self.runner:
            return
        if self.runner.has_open() and messagebox.askyesno("Open trades", "There are open LIVE trades.\nSquare them off now before stopping?"):
            self._bg(lambda: self.runner.square_off(None))
        self.runner.stop()

    def on_sq_sel(self):
        ids = [int(i) for i in self.t_trades.selection()]
        if not self.runner or not ids:
            messagebox.showinfo("Square-off", "Select one or more placed trades first.")
            return
        if messagebox.askyesno("Square-off", "Exit trade(s) %s now?" % ids):
            self._bg(lambda: self.runner.square_off(ids))

    def on_sq_all(self):
        if self.runner and messagebox.askyesno("Square-off ALL", "Exit ALL open placed trades now?"):
            self._bg(lambda: self.runner.square_off(None))

    def on_refresh_pos(self):
        if self.runner:
            self._bg(self.runner.refresh_positions_now)

    def on_fyers_login(self):
        cfg = self.collect()
        if not cfg:
            return
        try:
            url, state = fyers_login_url(cfg.get("fyers_app_id", ""), cfg.get("fyers_redirect_uri", ""))
            self.cfg = dict(cfg)
            self.cfg["fyers_login_state"] = state
            save_cfg(self.cfg)
            webbrowser.open(url)
            self.log("FYERS login page opened. Complete login, copy auth_code from redirect URL and paste it in Settings.")
            messagebox.showinfo("FYERS Login", "FYERS login opened in your browser.\n\nAfter login, copy the full redirect URL (or its auth_code value) and paste it into the FYERS auth_code field. Then click Generate / check FYERS token.")
        except Exception as e:
            messagebox.showerror("FYERS Login", str(e))

    def on_test_fyers(self):
        cfg = self.collect()
        if not cfg:
            return

        def work():
            tok = str(cfg.get("fyers_access_token", "")).strip()
            code = str(cfg.get("fyers_auth_code", "")).strip()
            if code:
                tok = fyers_exchange_auth_code(cfg.get("fyers_app_id", ""), cfg.get("fyers_app_secret", ""), code, cfg.get("fyers_login_state", ""))
            if not tok:
                raise RuntimeError("Paste the auth_code from the FYERS redirect URL, then click this button.")
            client = FyersClient(cfg.get("fyers_app_id", ""), tok)
            prof = client.profile()
            return tok, prof

        def done(res, err):
            if err:
                messagebox.showerror("FYERS token", str(err))
                return
            tok, prof = res
            self.vars["fyers_access_token"].set(tok)
            self.vars["fyers_auth_code"].set("")
            self.cfg.update(cfg)
            self.cfg["fyers_access_token"] = tok
            self.cfg["fyers_auth_code"] = ""
            self.cfg["fyers_login_state"] = ""
            save_cfg(self.cfg)
            data = prof.get("data", {}) if isinstance(prof, dict) else {}
            messagebox.showinfo("FYERS token", "Market-data login OK.\nProfile: %s\nToken expires daily at 6:30 AM; login again after expiry." % (data.get("name") or data.get("fy_id") or "verified"))
        self._bg(work, done)

    def on_test_at(self):
        cfg = self.collect()
        if cfg:
            self._bg(lambda: ATClient(cfg["at_api_key"], cfg["at_account"]).positions_rows(),
                     lambda r, e: messagebox.showerror("AutoTrader", str(e)) if e else
                     messagebox.showinfo("AutoTrader", "Connected OK. Position rows: %d" % len(r)))

    def _show_note(self, _e=None):
        sel = self.t_trades.selection()
        if sel and self.runner:
            for t in self.runner.snapshot()["trades"]:
                if str(t["id"]) == sel[0]:
                    self.lbl_note.config(text="Trade #%d: %s  (entry order: %s)" % (t["id"], t["note"] or "-", t["entry_order"] or "-"))

    def _fill(self, tv, rows):
        sig = repr(rows)
        if self._sig.get(id(tv)) == sig:
            return
        self._sig[id(tv)] = sig
        sel = tv.selection()
        tv.delete(*tv.get_children())
        for iid, vals, tag in rows:
            tv.insert("", "end", iid=iid, values=vals, tags=(tag,) if tag else ())
        for s in sel:
            if tv.exists(s):
                tv.selection_add(s)

    def tick(self):
        try:
            if self._new_log:
                lines, self._new_log = self._new_log, []
                self.txt.insert("end", "\n".join(lines) + "\n")
                self.txt.see("end")
            if self.runner:
                self._render(self.runner.snapshot())
        except Exception as e:
            self.txt.insert("end", "UI error: %s\n" % e)
        finally:
            self.root.after(1000, self.tick)

    def _render(self, s):
        self.lbl_status.config(text=s["status"])
        c = s["day"]["count"]
        self.lbl_info.config(text="Day %s | %s | %s | %sm | index %s -> ATM %s | qty/trade %s | trades today CE %s / PE %s (limit %s)" % (
            s["trade_day"] or "-", self.cfg["mode"], self.cfg["trade_mode"], self.cfg["timeframe"], f2(s["spot"]) or "-", s["atm"] or "-",
            s["qty"], c.get("CE", 0), c.get("PE", 0), self.cfg["max_trades"] if self.cfg["use_max_trades"] else "none"))
        self.lbl_pnl.config(text="Placed P&L closed %.2f | open %.2f | day %.2f" % (s["pnl_closed"], s["pnl_open"], s["day"]["pnl"]))
        self.lbl_alert.config(text=("ALERT: " + s["alert"]) if s["alert"] else "")
        rows = []
        for l in s["legs"]:
            i = l["info"]
            rows.append((l["name"], (l["name"], l["symbol"], f2(l["ltp"]), f2(i.get("close")), f2(i.get("vwap")), f2(i.get("upper")), f2(i.get("lower")), l["state"]), ""))
        self._fill(self.t_legs, rows)
        rows = []
        for t in s["trades"]:
            tag = "open" if t["status"] == "OPEN" else ("fail" if t["status"] != "CLOSED" else ("win" if (t["pnl"] or 0) > 0 else "loss"))
            rows.append((str(t["id"]), (t["id"], t["leg"], t["symbol"], t["side"], t["qty"], hms(t["entry_time"]), f2(t["entry_px"]), f2(t["sl"]),
                                        "ACTIVE" if t.get("trail_active") else "OFF", f2(t["tp"]), hms(t["exit_time"]), f2(t["exit_px"]), t["reason"],
                                        f2(t["pnl"]), t["source"], t["status"]), tag))
        self._fill(self.t_trades, rows)
        rows = []
        for n, r in enumerate(s["replay"], 1):
            rows.append((str(n), (n, r["chart"], r["action"], r["sig_t"].strftime("%H:%M"), r["entry_t"].strftime("%H:%M"), f2(r["entry"]), f2(r["sl"]),
                                  "ACTIVE" if r.get("trail_active") else "OFF", f2(r["tp"]), r["exit_t"].strftime("%H:%M") if r["exit_t"] else "-",
                                  f2(r["exit"]), r["reason"], f2(r["pnl"]), r["status"]), "replay"))
        self._fill(self.t_replay, rows)
        self._fill(self.t_sig, [(str(k), (e["time"], e["leg"], e["kind"], e["text"]), "") for k, e in enumerate(reversed(s["signals"]))])
        rows = []
        for k, p in enumerate(s["pos"]):
            pnl = p.get("pnl") or 0
            rows.append((str(k), (p["symbol"], p["cat"], p["net"], f2(p["buy_avg"]), f2(p["sell_avg"]), f2(p["ltp"]), f2(pnl)), "win" if pnl > 0 else ("loss" if pnl < 0 else "")))
        self._fill(self.t_pos, rows)
        self.lbl_pos.config(text=s["pos_msg"])


def run_gui():
    if tk is None:
        print("Tkinter not available - use --headless")
        sys.exit(1)
    root = tk.Tk()
    App(root)
    root.mainloop()


def print_trades(snap):
    print("\nPLACED TRADES")
    for t in snap["trades"]:
        print("%-3s %-3s %-4s qty %-4s in %-8s @ %-8s SL %-8s TP %-8s exit %-8s @ %-8s %-34s pnl %-9s %s %s" % (
            t["id"], t["leg"], t["side"], t["qty"], hms(t["entry_time"]), f2(t["entry_px"]), f2(t["sl"]), f2(t["tp"]),
            hms(t["exit_time"]), f2(t["exit_px"]), t["reason"], f2(t["pnl"]), t["source"], t["status"]))
    print("STRATEGY REPLAY")
    for n, r in enumerate(snap["replay"], 1):
        print("%-3d %-3s %-4s setup %s in %s @ %-8s SL %-8s TP %-8s exit %s @ %-8s %-28s pnl %s %s" % (
            n, r["chart"], r["action"], r["sig_t"].strftime("%H:%M"), r["entry_t"].strftime("%H:%M"), f2(r["entry"]), f2(r["sl"]),
            f2(r["tp"]), r["exit_t"].strftime("%H:%M") if r["exit_t"] else "-", f2(r["exit"]), r["reason"], f2(r["pnl"]), r["status"]))


def run_headless():
    cfg = load_cfg()
    r = Runner(cfg, lambda m: print("%s  %s" % (now_ist().strftime("%H:%M:%S"), m), flush=True))
    r.start()
    try:
        while r.is_alive():
            time.sleep(1)
    except KeyboardInterrupt:
        r.stop()
        r.join(10)
    print_trades(r.snapshot())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--headless", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        sys.exit(0 if selftest() else 1)
    if a.headless:
        run_headless()
    else:
        run_gui()


if __name__ == "__main__":
    main()