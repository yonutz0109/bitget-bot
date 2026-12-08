import requests
import hmac
import hashlib
import base64
import time
import json
import os
import math
import uuid
import signal
import sys
import logging
import csv
import threading
import http.server
import socketserver
from datetime import datetime
from collections import deque
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
from logging.handlers import RotatingFileHandler

__version__ = "30.0"

# ---------------- CONFIG ----------------
API_KEY = os.environ.get("BITGET_API_KEY", "")
SECRET_KEY = os.environ.get("BITGET_SECRET_KEY", "")
PASSPHRASE = os.environ.get("BITGET_PASSPHRASE", "")
TELEGRAM_TOKEN = os.environ.get("TELEGRAM_TOKEN", "")
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "")
DRY_RUN = os.environ.get("DRY_RUN", "true").lower() == "true"

BASE_URL = "https://api.bitget.com"

DATA_DIR = os.environ.get("DATA_DIR", ".")
try:
    os.makedirs(DATA_DIR, exist_ok=True)
except Exception as _e:
    print(f"ATENTIE: nu pot crea {DATA_DIR} ({_e}), folosesc directorul curent.")
    DATA_DIR = "."

HEALTH_PORT = int(os.environ.get("HEALTH_PORT", "8080"))

STATE_FILE = os.path.join(DATA_DIR, "bot_state.json")
LOG_FILE = os.path.join(DATA_DIR, "bot.log")
HEARTBEAT_FILE = os.path.join(DATA_DIR, "heartbeat.json")
TRADES_CSV = os.path.join(DATA_DIR, "trades.csv")

SYMBOLS = ["BTCUSDT", "ETHUSDT", "XRPUSDT", "BGBUSDT", "UNIUSDT", "DOGEUSDT",
           "SOLUSDT", "ADAUSDT", "LINKUSDT"]

# --- Indicatori ---
RSI_PERIOD = 14
RSI_BUY_15M = 45
RSI_MIN_1H = 32
RSI_MAX_1H = 60
RSI_SELL = 70

# --- Strategie Momentum ---
MOMENTUM_ENABLED = True
RSI_MOMENTUM_MIN = 50
RSI_MOMENTUM_MAX = 72
RSI_MOMENTUM_1H_MIN = 35
RSI_MOMENTUM_1H_MAX = 75
MOMENTUM_BREAKOUT_LOOKBACK = 10
MOMENTUM_BREAKOUT_MARGIN = 0.001

EMA_TOLERANCE = 0.985
# ═══════════════════════════════════════════════════════════════
# v30.0: COMUTATORUL MACRO
# ═══════════════════════════════════════════════════════════════
# Lipsea de la inceput si e motivul principal pentru care botul a pierdut
# constant din octombrie incoace. Toate filtrele de pana acum se uitau la
# ore sau zile (EMA50 pe 1h/4h); niciunul nu stia ca BTC a cazut de la
# ~$83.000 la sub $60.000 si ETH de la ~$2.672 la ~$1.463. Botul cumpara
# scaderi intr-o piata care scadea de cinci saptamani.
#
# Regula are DOUA parti, deliberat banale si NEREGLATE pe datele noastre:
#
#   1. STRUCTURA — media mobila de 200 de zile pe BTC. E cea mai folosita
#      linie bull/bear din piata, exista de dinainte de botul asta si nu am
#      ales-o eu potrivind-o pe istoricul nostru (exact ca sa nu repet
#      greseala pragului ADX, calibrat pe o luna si inutil luna urmatoare).
#
#   2. ACUM — media pe 20 de zile si DIRECTIA ei fata de acum 5 zile.
#      Asta e partea care raspunde la "cum merge piata in momentul asta".
#      MA200 singura e lenta: ar fi reactionat la caderea din noiembrie cu
#      vreo doua saptamani intarziere. MA20 reactioneaza in cateva zile.
#
# ATENTIE la o confuzie usoara: regula NU se uita la date vechi ca sa decida.
# Se recalculeaza din pretul de ACUM, la fiecare ora. Cele 200 de zile sunt
# doar fereastra peste care se face media — ca o temperatura medie, nu ca o
# prognoza din trecut. Istoricul lung e util doar ca sa POT TESTA regula.
#
# Longurile noi sunt permise doar cand pretul e peste MA200 SI MA20 urca.
# Pozitiile deja deschise sunt gestionate normal mai departe (stop, trailing,
# plase) — comutatorul opreste doar intrarile, niciodata iesirile.
MACRO_REGIME_ENABLED = True
MACRO_REGIME_SYMBOL = "BTCUSDT"
MACRO_REGIME_MA_DAYS = 200        # structura: bull sau bear
MACRO_REGIME_FAST_MA_DAYS = 20    # acum: directia curenta
MACRO_REGIME_FAST_SLOPE_DAYS = 5  # fata de acum cate zile masuram panta MA20
MACRO_REGIME_RECHECK_SECONDS = 3600
# Fara marja de bunavointa: o toleranta ca EMA_TOLERANCE=0.985 e exact ce a
# facut filtrele vechi inutile intr-o coborare lenta, unde pretul sta lipit
# pe sub linie si tot trece.
MACRO_REGIME_TOLERANCE = 1.0
# v29.8: filtre de DIRECTIE pentru mean-reversion. Analiza a 24 tranzactii
# (15 oct - 1 nov) a aratat ca intrarile mean-reversion cu Regim=TREND au dat
# net -$0.36 din -$0.63 total, iar cele cu ADX>30 singure -$0.33 cu 6 stopuri
# din 9 tranzactii. Cauza: ADX masoara PUTEREA trendului, nu DIRECTIA — o
# scadere violenta are ADX mare, iar codul vechi SLABEA filtrul exact atunci.
EMA_SLOPE_LOOKBACK = 6       # cate lumanari inapoi comparam EMA50
EMA_SLOPE_MIN = 0.0          # EMA50 trebuie sa fie mai sus decat acum 6 lumanari
MEAN_REV_EMA_TOLERANCE = 1.0 # pt mean-reversion pretul trebuie CHIAR peste EMA50
# v29.9: MEAN_REV_BLOCK_ADX (era 30) ELIMINAT. Motiv: analiza a 8 tranzactii
# (29 nov - 3 dec) a aratat ca filtrul v29.8 nu s-a declansat practic niciodata.
# ADX la intrare pe cele 8: 19.87 20.25 20.64 21.07 25.89 26.65 28.48 30.56 —
# o SINGURA tranzactie peste pragul de 30, si aia a iesit pe castig. Toate cele
# 5 pierderi au venit pe sub prag. Pragul fusese calibrat pe octombrie, unde
# tranzactiile proaste aveau ADX 31-42; in decembrie piata are alta textura.
# Concluzia: un prag numeric potrivit pe o luna de date e inutil luna urmatoare.
# Acum regula e neconditionata — mean-reversion intra DOAR daca EMA50 urca,
# indiferent de ADX. Nimic de reglat, deci nimic de supra-potrivit.
EMA_PERIOD_TREND = 50
EMA_PERIOD_MACRO = 30

# --- Risk Management ---
RISK_PER_TRADE = 0.02
MAX_ALLOCATION_PER_TRADE = 0.35
MIN_TRADE_USDT = 5
RANGE_SIZE_MULTIPLIER = 0.5
MAX_TOTAL_EXPOSURE_PCT = 0.75
MAX_DAILY_DRAWDOWN_PCT = 0.05
FEE_RATE_PER_SIDE = 0.001

# --- Stop Loss & Trailing ---
TRAILING_TRIGGER = 0.025
TRAILING_DISTANCE_BASE = 0.015
TRAILING_DISTANCE_MAX = 0.035
TRAILING_ADX_REF = 20
TRAILING_DISTANCE = TRAILING_DISTANCE_BASE

def compute_trailing_distance(adx):
    if not adx or adx <= TRAILING_ADX_REF:
        return TRAILING_DISTANCE_BASE
    extra = (adx - TRAILING_ADX_REF) / 100.0
    return min(TRAILING_DISTANCE_BASE * (1 + extra), TRAILING_DISTANCE_MAX)

# v29.7 FIX CRITIC: PROTECTED_STOP_RATIOS din v29.5 era REGLAT GRESIT si taia
# castigurile la $0.01 bucata. Analiza tranzactiilor 24-28 sept:
#   iesiri prin RSI          : 3 tranzactii, media +$0.070
#   iesiri prin stop protejat: 4 tranzactii, media +$0.010   <-- problema
#   iesiri prin stop-loss    : 4 tranzactii, media -$0.130
# Cauza: (0.5, 0.3) inseamna ca plasa se armeaza la 50% din stop si se aseaza
# la 30% din stop — distanta intre ele e doar 0.2 x stop. La un stop de 1.2%,
# pretul atinge +0.6%, plasa se pune la +0.36%, si e de ajuns o retragere de
# 0.24% (zgomot de cateva minute pe BTC) ca sa iesim la +0.3% brut = +0.1% net.
# Practic ORICE tranzactie care atingea +0.6% era executata fortat la $0.01,
# in timp ce pierderile mergeau pana la stopul intreg (-1.4% .. -2.6% net).
# Plafon pe castiguri, pierderi libere — exact invers decat trebuia.
#
# v29.7: plasa se armeaza abia cand profitul ajunge la MARIMEA STOPULUI INTREG,
# iar podeaua sta la cel putin ~0.6 x stop sub pragul de armare, nu la 0.2 x stop.
PROTECTED_STOP_RATIOS = [
    (1.0, 0.40),
    (1.8, 1.00),
    (2.6, 1.80),
]
# v29.7: podeaua nu coboara niciodata sub acest prag brut, indiferent cat de mic
# e stop_pct. 0.6% brut - 0.2% taxe dus-intors = +0.4% net, adica de 4x mai mult
# decat +0.1% net cat producea versiunea veche.
PROTECTED_STOP_MIN_FLOOR = 0.006
PARTIAL_PROFIT_TRIGGER = 0.025
RSI_SELL_MIN_DROP_FROM_PEAK = 0.003
RSI_SELL_REQUIRES_PROFIT = True
# v29.7: urcat 0.002 -> 0.004. La 0.2% (taxele dus-intors) practic vindeam la
# zero. Nicio iesire in afara de stopul dur nu mai are voie sub +0.4% net.
RSI_SELL_MIN_NET_PROFIT = 0.004

REENTRY_ENABLED = True
REENTRY_WINDOW_MINUTES = 60
REENTRY_ADX_MIN = 30

# --- Time & Position ---
COOLDOWN_MINUTES = 45
MAX_CONCURRENT_POSITIONS = 3
MAX_HOLD_HOURS = 168

# --- Volatilitate ---
ATR_PERIOD = 14

# --- Volum & Spread ---
MIN_VOLUME_RATIO = 1.1
MAX_SPREAD_PCT = 0.003
MOMENTUM_REQUIRES_GREEN_CANDLE = True

# --- Correlation ---
CORRELATION_WINDOW = 50
MAX_CORRELATION = 0.92

# --- Market Regime ---
ADX_PERIOD = 14
ADX_TREND_THRESHOLD = 20
REQUIRE_TREND_REGIME = False
ALLOW_MOMENTUM_IN_RANGE = False

# --- Trend Continuation ---
TREND_CONTINUATION_ENABLED = True
TREND_CONTINUATION_SYMBOLS = ["BTCUSDT", "ETHUSDT"]
TREND_CONTINUATION_ADX_MIN = 30
TREND_CONTINUATION_PULLBACK_LOOKBACK = 8
TREND_CONTINUATION_PULLBACK_MIN = 0.003
TREND_CONTINUATION_PULLBACK_MAX = 0.02
TREND_CONTINUATION_RSI_MIN = 40
TREND_CONTINUATION_RSI_MAX = 78
TREND_CONTINUATION_REQUIRES_GREEN_CANDLE = True

# --- Short Continuation ---
SHORT_CONTINUATION_ENABLED = True
SHORT_CONTINUATION_ADX_MIN = 30
SHORT_CONTINUATION_BOUNCE_LOOKBACK = 8
SHORT_CONTINUATION_BOUNCE_MIN = 0.003
SHORT_CONTINUATION_BOUNCE_MAX = 0.02
SHORT_CONTINUATION_RSI_MIN = 22
SHORT_CONTINUATION_RSI_MAX = 60
SHORT_CONTINUATION_REQUIRES_RED_CANDLE = True

# --- Filtru BTC ---
BTC_SYMBOL = "BTCUSDT"
BTC_DROP_THRESHOLD = 0.04
BTC_DROP_LOOKBACK_H = 4
BTC_EMA_TOLERANCE = 0.99

# --- Fear & Greed Index ---
FEAR_GREED_ENABLED = False
FEAR_GREED_EXTREME_THRESHOLD = 15
FEAR_GREED_CACHE_MINUTES = 30

# --- Filtru piata generala crypto ---
MARKET_TREND_ENABLED = False
MARKET_DROP_THRESHOLD = 0.03
MARKET_TREND_CACHE_MINUTES = 15

REQUEST_TIMEOUT = 10
# v29.6: LOOP_INTERVAL redus de la 120s la 45s. Motiv: BGB a iesit la -2.5%
# desi stopul era 1.2% — pretul a trecut mult sub nivelul de stop intre doua
# verificari consecutive (la 2 minute distanta), iar botul a vandut abia la
# urmatoarea verificare, la un pret mult mai prost. Verificand mai des,
# fereastra in care pretul poate "aluneca" sub stop se reduce de ~3x.
# Costul: mai multe apeluri API, dar rate limiter-ul (8 req/s) le gestioneaza.
LOOP_INTERVAL = 45

# ═══════════════════════════════════════════════════════════════
# v29.6 NOU: STOP-LOSS REAL LA EXCHANGE
# ═══════════════════════════════════════════════════════════════
# Pana acum, stop-loss-ul exista DOAR in mintea botului: el verifica periodic
# pretul si, daca trecuse sub prag, trimitea un ordin de vanzare la piata.
# Problema: intre doua verificari pretul poate cadea mult sub prag (exact ce
# s-a intamplat cu BGB: stop 1.2%, iesire reala -2.5%).
# Acum, imediat dupa ce cumparam, plasam SI un ordin stop-loss REAL pe Bitget.
# Acesta sta la exchange si se declanseaza automat, instant, chiar daca botul
# e oprit, repornit sau intarziat — nu mai depinde de ciclul de verificare.
# Botul isi pastreaza si logica interna (plase de siguranta, trailing, RSI),
# care poate inchide pozitia mai devreme daca e cazul; in acel caz anulam
# intai ordinul de la exchange, ca sa nu ramana un ordin orfan.
EXCHANGE_STOP_LOSS_ENABLED = True

# ═══════════════════════════════════════════════════════════════
# FUTURES SHORT
# ═══════════════════════════════════════════════════════════════
# v29.10: OPRIT. Modulul de short a stat pornit din v29 (august) si nu a
# deschis NICIODATA o pozitie, inclusiv in caderea BTC de la ~$83.000 (1 nov)
# la ~$60.000 (5 dec). Nu a fost lipsa de ocazii — sunt trei defecte in lant,
# toate tacute. Daca se reporneste vreodata, ASTEA trebuie reparate intai:
#
#   1. CONDITIE AUTO-ANULATA (intrarea principala, "short-breakdown"):
#      breakdown_ok cere pretul sub minimul ultimelor 10 lumanari, iar
#      rsi_ok cere 55 < RSI < 78. Cand pretul face un minim nou, RSI e
#      aproape mereu 20-45; intersectia celor doua e practic goala. Banda
#      55-78 are sens doar pentru shortarea unui reviriment supracumparat
#      (ce face deja short-continuation), nu pentru un breakdown. Pe
#      breakdown ar trebui doar un PRAG DE JOS (sa nu shortam in
#      capitulare), nu o banda.
#
#   2. MARIME SUB MINIM: MAX_FUTURES_EXPOSURE_PCT=0.30 plafoneaza notionalul
#      la 30% din equity, iar MIN_FUTURES_TRADE_USDT=10 arunca orice e sub
#      $10. Sub ~$33 equity ordinul e sarit mereu, indiferent de semnal.
#
#   3. ROTUNJIRE CARE DA ZERO: compute_futures_size face
#      math.floor(size*1000)/1000, adica 3 zecimale fixe pentru toate
#      monedele. Pe BTC la $60.000, orice sub 0.001 BTC (~$60 notional)
#      devine 0.000 — tacut, fara eroare in log. Ca plafonul de 30% sa
#      ajunga la $60 ar trebui ~$200 equity. Reparatia corecta e sa citim
#      volumePlace si minTradeNum reale de la
#      /api/v2/mix/market/contracts, nu sa rotunjim fix.
#
# Peste toate astea: minimele reale Bitget (ETH perpetual ~0.01 ETH ≈ $27)
# depasesc intregul buget de expunere la un cont de ~$50. Deci chiar reparat,
# shortul nu poate tranzactiona pana nu creste contul semnificativ.
# Si de retinut: in backtest shortul a iesit la -3%, cu 5 din 6 ferestre
# out-of-sample pe minus. Repornirea lui nu e automat o veste buna.
FUTURES_ENABLED = False
FUTURES_LEVERAGE = 2
FUTURES_MARGIN_MODE = "isolated"
FUTURES_PRODUCT_TYPE = "USDT-FUTURES"
FUTURES_MARGIN_COIN = "USDT"
FUTURES_SYMBOLS = ["BTCUSDT", "ETHUSDT", "SOLUSDT"]
MAX_FUTURES_POSITIONS = 2
MAX_FUTURES_EXPOSURE_PCT = 0.30
MIN_FUTURES_TRADE_USDT = 10

SHORT_RSI_MIN = 55
SHORT_RSI_MAX = 78
SHORT_BREAKOUT_LOOKBACK = 10
SHORT_BREAKOUT_MARGIN = 0.001
SHORT_REQUIRES_RED_CANDLE = True

if not DRY_RUN and not (API_KEY and SECRET_KEY and PASSPHRASE):
    print("EROARE: lipsesc credențialele Bitget și DRY_RUN=false. Opresc botul.")
    sys.exit(1)

# ---------------- LOGGING ----------------
logging.basicConfig(
    level=logging.INFO,
    format='%(asctime)s | %(levelname)s | %(message)s',
    handlers=[
        RotatingFileHandler(LOG_FILE, maxBytes=10_485_760, backupCount=3),
        logging.StreamHandler(sys.stdout)
    ]
)
logger = logging.getLogger("bot")

def log_json(event_type, data):
    entry = {"timestamp": datetime.now().isoformat(), "event": event_type, "data": data}
    logger.info(json.dumps(entry))

class RateLimiter:
    def __init__(self, rate=8.0, per=1.0):
        self._rate = rate
        self._per = per
        self._allowance = rate
        self._last_check = time.monotonic()
        self._lock = threading.Lock()

    def acquire(self, tokens=1.0):
        with self._lock:
            now = time.monotonic()
            elapsed = now - self._last_check
            self._last_check = now
            self._allowance += elapsed * (self._rate / self._per)
            if self._allowance > self._rate:
                self._allowance = self._rate
            if self._allowance < tokens:
                sleep_needed = (tokens - self._allowance) / (self._rate / self._per)
                time.sleep(sleep_needed)
                self._allowance = 0.0
                self._last_check = time.monotonic()
            else:
                self._allowance -= tokens

rate_limiter = RateLimiter(rate=8.0, per=1.0)

session = requests.Session()
retry_cfg = Retry(total=3, backoff_factor=0.5, status_forcelist=[429, 500, 502, 503, 504])
session.mount("https://", HTTPAdapter(max_retries=retry_cfg))

class CircuitBreaker:
    def __init__(self, threshold=5, cooldown_seconds=60.0):
        self.threshold = threshold
        self.cooldown = cooldown_seconds
        self._failures = 0
        self._tripped_until = None
        self._lock = threading.Lock()

    def record_success(self):
        with self._lock:
            self._failures = 0
            self._tripped_until = None

    def record_failure(self):
        with self._lock:
            self._failures += 1
            if self._failures >= self.threshold:
                self._tripped_until = time.monotonic() + self.cooldown
                logger.warning(f"Circuit breaker DECLANSAT pentru {self.cooldown}s")
                return True
            return False

    def is_open(self):
        with self._lock:
            if self._tripped_until is None:
                return False
            if time.monotonic() >= self._tripped_until:
                self._tripped_until = None
                self._failures = 0
                return False
            return True

circuit_breaker = CircuitBreaker(threshold=5, cooldown_seconds=60.0)

def send_telegram(msg):
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID: return
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    for attempt in range(1, 4):
        try:
            rate_limiter.acquire()
            r = session.post(url, json={"chat_id": TELEGRAM_CHAT_ID, "text": msg}, timeout=REQUEST_TIMEOUT)
            if r.status_code == 200:
                return
            logger.error(f"Telegram HTTP {r.status_code} (incercarea {attempt}/3): {r.text[:200]}")
        except Exception as e:
            logger.error(f"Telegram error (incercarea {attempt}/3): {e}")
        if attempt < 3:
            time.sleep(2 * attempt)
    logger.error(f"❌ Mesaj Telegram PIERDUT definitiv dupa 3 incercari: {msg[:100]}")

def format_block_stats():
    if not block_stats:
        return "📊 Încă niciun blocaj înregistrat (sau botul tocmai a pornit)."
    total = sum(block_stats.values())
    lines = [f"📊 Motive pentru care NU am cumpărat"]
    if block_stats_since:
        lines.append(f"(de la {block_stats_since})")
    lines.append(f"Total verificări blocate: {total}\n")
    for reason, count in sorted(block_stats.items(), key=lambda x: -x[1]):
        pct = 100 * count / total if total else 0
        lines.append(f"{reason}: {count} ({pct:.0f}%)")
    lines.append("\n💡 Filtrul din capul listei e cel mai bun candidat de relaxat.")
    return "\n".join(lines)

def check_telegram_commands():
    global bot_paused, telegram_last_update_id, block_stats, block_stats_since
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        return
    try:
        url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/getUpdates"
        params = {"offset": telegram_last_update_id + 1, "timeout": 0, "limit": 20}
        rate_limiter.acquire()
        r = session.get(url, params=params, timeout=REQUEST_TIMEOUT)
        if r.status_code != 200:
            return
        results = r.json().get("result", [])
        for update in results:
            telegram_last_update_id = max(telegram_last_update_id, update.get("update_id", 0))
            msg = update.get("message", {})
            chat_id = str(msg.get("chat", {}).get("id", ""))
            text = msg.get("text", "").strip().lower()
            msg_date = msg.get("date", 0)
            if chat_id != str(TELEGRAM_CHAT_ID):
                continue
            if msg_date and msg_date < bot_start_time - 5:
                continue
            if text in ("/pause", "pauza", "/pauza"):
                if not bot_paused:
                    bot_paused = True
                    logger.info("⏸️ Bot PAUZAT manual prin Telegram.")
                    send_telegram("⏸️ Bot pauzat. Nu mai deschid poziții noi (long sau short).\nPozițiile existente rămân gestionate normal.\nScrie /resume ca să reiau.")
                else:
                    send_telegram("⏸️ Botul e deja pauzat.")
            elif text in ("/resume", "reia", "/reia", "/start_bot"):
                if bot_paused:
                    bot_paused = False
                    logger.info("▶️ Bot REPORNIT manual prin Telegram.")
                    send_telegram("▶️ Bot repornit. Reiau căutarea de oportunități noi.")
                else:
                    send_telegram("▶️ Botul rulează deja normal.")
            elif text in ("/status",):
                mode_txt = "⏸️ PAUZAT" if bot_paused else "▶️ ACTIV"
                pos_txt = ", ".join(positions.keys()) if positions else "niciuna"
                fut_txt = ", ".join(futures_positions.keys()) if futures_positions else "niciuna"
                # v30.0: aratam si regimul macro — folosim valoarea din cache,
                # nu fortam o cerere noua doar pentru /status
                if not MACRO_REGIME_ENABLED:
                    macro_txt = "comutator dezactivat"
                elif macro_regime_bull is None:
                    macro_txt = "inca nedeterminat"
                else:
                    macro_txt = f"{'🟢 BULL - long permis' if macro_regime_bull else '🔴 BEAR - long blocat'}\n{macro_regime_detail}"
                send_telegram(f"{mode_txt}\nLong (Spot): {len(positions)}/{MAX_CONCURRENT_POSITIONS} ({pos_txt})\n"
                              + (f"Short (Futures): {len(futures_positions)}/{MAX_FUTURES_POSITIONS} ({fut_txt})\n" if FUTURES_ENABLED else "")
                              + f"PnL azi: {daily_realized_pnl:+.2f} USDT\n"
                              f"🌍 Regim macro: {macro_txt}")
            elif text in ("/stats", "/statistici"):
                send_telegram(format_block_stats())
            elif text in ("/resetstats",):
                block_stats = {}
                block_stats_since = datetime.now().strftime("%d.%m %H:%M")
                save_state()
                send_telegram("🔄 Statisticile de blocaje au fost resetate.")
        if results:
            save_state()
    except Exception as e:
        logger.warning(f"Telegram getUpdates eroare (ignor, reincerc urmatorul ciclu): {e}")

def sign(message, secret):
    mac = hmac.new(bytes(secret, encoding='utf8'), bytes(message, encoding='utf-8'), digestmod='sha256')
    return base64.b64encode(mac.digest()).decode()

def get_timestamp():
    return str(int(time.time() * 1000))

def get_headers(method, path, body=""):
    ts = get_timestamp()
    msg = ts + method.upper() + path + (body if body else "")
    return {
        "ACCESS-KEY": API_KEY, "ACCESS-SIGN": sign(msg, SECRET_KEY),
        "ACCESS-TIMESTAMP": ts, "ACCESS-PASSPHRASE": PASSPHRASE,
        "Content-Type": "application/json", "locale": "en-US"
    }

def safe_request(method, url, headers=None, data=None, params=None):
    if circuit_breaker.is_open():
        logger.warning("Circuit breaker DESCHIS — sar peste cerere")
        return None
    try:
        rate_limiter.acquire()
        r = session.request(method, url, headers=headers, data=data, params=params, timeout=REQUEST_TIMEOUT)
        if r.status_code != 200:
            try:
                body = r.json()
                bitget_msg = body.get("msg", "")
                bitget_code = body.get("code", "")
                logger.error(f"HTTP {r.status_code} la {url} — Bitget code={bitget_code}, msg={bitget_msg}")
                if r.status_code >= 500 or r.status_code == 429:
                    circuit_breaker.record_failure()
                return body
            except ValueError:
                logger.error(f"HTTP {r.status_code} la {url}: {r.text[:300]}")
                if r.status_code >= 500 or r.status_code == 429:
                    circuit_breaker.record_failure()
                return None
        circuit_breaker.record_success()
        return r.json()
    except Exception as e:
        logger.error(f"Eroare rețea la {url}: {e}")
        circuit_breaker.record_failure()
        return None

positions = {}
futures_positions = {}
last_sell_time = {}
price_history = {}
virtual_balance = None
daily_realized_pnl = 0.0
daily_pnl_date = None
bot_paused = False
telegram_last_update_id = 0
bot_start_time = 0.0
block_stats = {}
block_stats_since = None
_futures_leverage_set = set()
reentry_armed = {}
reentry_armed_short = {}
# v30.0: starea regimului macro (comutatorul mare). None = inca nedeterminat.
macro_regime_bull = None
macro_regime_checked_at = 0.0
macro_regime_detail = "nedeterminat"

def update_heartbeat(status="ok", extra=None):
    try:
        hb = {"timestamp": datetime.now().isoformat(), "status": status,
              "positions_count": len(positions), "futures_count": len(futures_positions),
              "dry_run": DRY_RUN, "version": __version__, "extra": extra or {}}
        with open(HEARTBEAT_FILE, "w") as f: json.dump(hb, f)
    except Exception as e: logger.error(f"Heartbeat error: {e}")

class HealthHandler(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        try:
            if os.path.exists(HEARTBEAT_FILE):
                with open(HEARTBEAT_FILE, "r") as f:
                    hb = json.load(f)
                status = hb.get("status", "ok")
                code = 200 if status == "ok" else 503
            else:
                code, hb = 503, {"status": "no heartbeat"}
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.end_headers()
            self.wfile.write(json.dumps(hb).encode())
        except Exception:
            self.send_response(500)
            self.end_headers()

    def log_message(self, format, *args):
        pass

def start_health_server(port=HEALTH_PORT):
    def _serve():
        with socketserver.TCPServer(("", port), HealthHandler) as httpd:
            httpd.serve_forever()
    t = threading.Thread(target=_serve, daemon=True, name="health-server")
    t.start()
    logger.info(f"Health server ascultă pe portul {port}")
    return t

def load_state():
    global positions, futures_positions, last_sell_time, price_history, virtual_balance
    global daily_realized_pnl, daily_pnl_date, bot_paused, telegram_last_update_id
    global block_stats, block_stats_since, _futures_leverage_set
    global reentry_armed, reentry_armed_short
    if os.path.exists(STATE_FILE):
        try:
            with open(STATE_FILE, "r") as f: saved = json.load(f)
            positions = saved.get("positions", {})
            futures_positions = saved.get("futures_positions", {})
            last_sell_time = saved.get("last_sell_time", {})
            virtual_balance = saved.get("virtual_balance", None)
            daily_realized_pnl = saved.get("daily_realized_pnl", 0.0)
            daily_pnl_date = saved.get("daily_pnl_date", None)
            bot_paused = saved.get("bot_paused", False)
            telegram_last_update_id = saved.get("telegram_last_update_id", 0)
            block_stats = saved.get("block_stats", {})
            block_stats_since = saved.get("block_stats_since", None)
            _futures_leverage_set = set(saved.get("_futures_leverage_set", []))
            reentry_armed = saved.get("reentry_armed", {})
            reentry_armed_short = saved.get("reentry_armed_short", {})
            ph_raw = saved.get("price_history", {})
            price_history = {k: deque(v, maxlen=CORRELATION_WINDOW*2) for k, v in ph_raw.items()}
            logger.info(f"Stare încărcată: {len(positions)} long + {len(futures_positions)} short"
                        + (" | ⏸️ PAUZAT" if bot_paused else ""))
        except Exception as e:
            logger.error(f"Nu am putut încărca starea: {e}")
            positions, last_sell_time, price_history = {}, {}, {}

def save_state():
    tmp = STATE_FILE + ".tmp"
    try:
        state = {
            "positions": positions,
            "futures_positions": futures_positions,
            "last_sell_time": last_sell_time,
            "virtual_balance": virtual_balance,
            "daily_realized_pnl": daily_realized_pnl,
            "daily_pnl_date": daily_pnl_date,
            "bot_paused": bot_paused,
            "telegram_last_update_id": telegram_last_update_id,
            "block_stats": block_stats,
            "block_stats_since": block_stats_since,
            "price_history": {k: list(v) for k, v in price_history.items()},
            "_futures_leverage_set": list(_futures_leverage_set),
            "reentry_armed": reentry_armed,
            "reentry_armed_short": reentry_armed_short
        }
        with open(tmp, "w") as f: json.dump(state, f, indent=2)
        os.replace(tmp, STATE_FILE)
    except Exception as e: logger.error(f"Save state error: {e}")

def handle_shutdown(signum, frame):
    logger.info("Semnal de oprire primit, salvez starea...")
    save_state()
    sys.exit(0)

quantity_precision = {}

def load_symbol_precision():
    path = "/api/v2/spot/public/symbols"
    data = safe_request("GET", BASE_URL + path)
    if data and data.get("code") == "00000":
        for s in data.get("data", []):
            sym = s.get("symbol", "")
            if sym in SYMBOLS: quantity_precision[sym] = int(s.get("quantityPrecision", 4))
    else:
        for s in SYMBOLS: quantity_precision[s] = 4

def floor_qty(symbol, qty):
    decimals = quantity_precision.get(symbol, 4)
    factor = 10 ** decimals
    return math.floor(qty * factor) / factor

def get_spot_balance(coin="USDT"):
    if DRY_RUN and coin == "USDT":
        return virtual_balance if virtual_balance is not None else 0.0
    path = "/api/v2/spot/account/assets"
    full_path = path + f"?coin={coin}"
    headers = get_headers("GET", full_path)
    data = safe_request("GET", BASE_URL + full_path, headers=headers)
    if data and data.get("code") == "00000":
        for asset in data.get("data", []):
            if asset["coin"] == coin: return float(asset["available"])
    return 0.0

def reconcile_position_balance(symbol, coin, pos):
    real_balance = get_spot_balance(coin)
    tracked_qty = pos["quantity"]
    if real_balance <= 0:
        logger.warning(f"⚠️ {symbol}: balanta reala {coin}=0, dar pozitia interna avea qty={tracked_qty}. Sterg pozitia (desincronizata).")
        send_telegram(
            f"⚠️ {symbol}: Poziție desincronizată detectată — balanța reală de {coin} e 0, "
            f"dar botul credea că are {tracked_qty}. Am șters poziția din evidența internă "
            f"(fără să înregistrez PnL - verifică manual istoricul de tranzacții pe Bitget)."
        )
        return None
    diff_ratio = abs(real_balance - tracked_qty) / max(tracked_qty, 1e-9)
    if diff_ratio > 0.01:
        logger.warning(f"⚠️ {symbol}: qty interna {tracked_qty} != balanta reala {real_balance}. Corectez.")
        send_telegram(
            f"⚠️ {symbol}: Am corectat cantitatea internă de la {tracked_qty} "
            f"la balanța reală {real_balance:.6f} {coin} (SELL eșuase din cauza dezacordului)."
        )
        pos["quantity"] = real_balance
        save_state()
    return pos["quantity"]

def normalize_candles(candles):
    if not candles:
        return []
    try:
        return sorted(candles, key=lambda c: int(c[0]))
    except (ValueError, TypeError, IndexError) as e:
        logger.warning(f"Nu pot sorta candelele dupa timestamp ({e}), le las asa cum au venit.")
        return candles

def get_candles(symbol, granularity="15min", limit=150):
    path = f"/api/v2/spot/market/candles?symbol={symbol}&granularity={granularity}&limit={limit}"
    data = safe_request("GET", BASE_URL + path)
    raw = data.get("data", []) if data and data.get("code") == "00000" else []
    return normalize_candles(raw)

def get_orderbook(symbol, limit=5):
    path = f"/api/v2/spot/market/orderbook?symbol={symbol}&limit={limit}"
    data = safe_request("GET", BASE_URL + path)
    return data.get("data", {}) if data and data.get("code") == "00000" else None

def get_closes(candles): return [float(c[4]) for c in candles]
def get_volumes(candles): return [float(c[5]) for c in candles]
def get_highs(candles): return [float(c[2]) for c in candles]
def get_lows(candles): return [float(c[3]) for c in candles]
def get_opens(candles): return [float(c[1]) for c in candles]

def get_current_price(symbol):
    path = f"/api/v2/spot/market/tickers?symbol={symbol}"
    data = safe_request("GET", BASE_URL + path)
    if data and data.get("code") == "00000":
        tickers = data.get("data", [])
        if tickers: return float(tickers[0]["lastPr"])
    return 0.0

def get_spread(symbol):
    ob = get_orderbook(symbol, limit=1)
    if not ob: return 1.0
    bids, asks = ob.get("bids", []), ob.get("asks", [])
    if not bids or not asks: return 1.0
    bid, ask = float(bids[0][0]), float(asks[0][0])
    mid = (bid + ask) / 2
    return (ask - bid) / mid if mid > 0 else 1.0

def calculate_rsi_ema(closes, period=14):
    if len(closes) < period + 1: return 50.0
    deltas = [closes[i] - closes[i-1] for i in range(1, len(closes))]
    gains = [max(d, 0) for d in deltas]
    losses = [abs(min(d, 0)) for d in deltas]
    avg_gain = sum(gains[:period]) / period
    avg_loss = sum(losses[:period]) / period
    k = 1 / period
    for i in range(period, len(gains)):
        avg_gain = gains[i] * k + avg_gain * (1 - k)
        avg_loss = losses[i] * k + avg_loss * (1 - k)
    if avg_loss == 0: return 100.0
    rs = avg_gain / avg_loss
    return round(100 - (100 / (1 + rs)), 2)

def calculate_ema(closes, period=50):
    if len(closes) < period: return None
    ema = sum(closes[:period]) / period
    k = 2 / (period + 1)
    for price in closes[period:]: ema = price * k + ema * (1 - k)
    return ema

def calculate_ema_slope(closes, period=50, lookback=6):
    """v29.8: panta EMA — cat la suta e EMA de acum fata de EMA de acum
    `lookback` lumanari. Pozitiv = EMA urca, negativ = EMA coboara.

    Motiv: pana acum botul verifica doar 'pretul e peste EMA50', cu toleranta
    de 1.5% (EMA_TOLERANCE=0.985). Intr-o scadere lenta pretul sta exact in
    acea banda si filtrul nu blocheaza nimic, desi EMA coboara clar. Panta
    spune directia, nu doar pozitia.
    """
    if len(closes) < period + lookback:
        return None
    now = calculate_ema(closes, period)
    past = calculate_ema(closes[:-lookback], period)
    if now is None or past is None or past == 0:
        return None
    return (now - past) / past


def calculate_atr(highs, lows, closes, period=14):
    if len(closes) < period + 1: return None
    trs = []
    for i in range(1, len(closes)):
        tr1 = highs[i] - lows[i]
        tr2 = abs(highs[i] - closes[i-1])
        tr3 = abs(lows[i] - closes[i-1])
        trs.append(max(tr1, tr2, tr3))
    atr = sum(trs[:period]) / period
    k = 2 / (period + 1)
    for tr in trs[period:]: atr = tr * k + atr * (1 - k)
    return atr

def calculate_adx(highs, lows, closes, period=14):
    if len(closes) < period * 2 + 1: return None
    trs, plus_dm, minus_dm = [], [], []
    for i in range(1, len(closes)):
        tr1, tr2, tr3 = highs[i] - lows[i], abs(highs[i] - closes[i-1]), abs(lows[i] - closes[i-1])
        trs.append(max(tr1, tr2, tr3))
        up_move, down_move = highs[i] - highs[i-1], lows[i-1] - lows[i]
        plus_dm.append(up_move if (up_move > down_move and up_move > 0) else 0)
        minus_dm.append(down_move if (down_move > up_move and down_move > 0) else 0)
    atr, plus_sm, minus_sm = sum(trs[:period]), sum(plus_dm[:period]), sum(minus_dm[:period])
    dx_values = []
    for i in range(period, len(trs)):
        atr = atr - (atr / period) + trs[i]
        plus_sm = plus_sm - (plus_sm / period) + plus_dm[i]
        minus_sm = minus_sm - (minus_sm / period) + minus_dm[i]
        plus_di = 100 * (plus_sm / atr) if atr > 0 else 0
        minus_di = 100 * (minus_sm / atr) if atr > 0 else 0
        di_sum = plus_di + minus_di
        dx = 100 * abs(plus_di - minus_di) / di_sum if di_sum > 0 else 0
        dx_values.append(dx)
    if len(dx_values) < period: return None
    adx = sum(dx_values[:period]) / period
    for dx in dx_values[period:]: adx = (adx * (period - 1) + dx) / period
    return round(adx, 2)

def calculate_vwap(candles, lookback=20):
    if not candles: return None
    total_pv, total_v = 0, 0
    for c in candles[-lookback:]:
        tp = (float(c[2]) + float(c[3]) + float(c[4])) / 3
        v = float(c[5])
        total_pv += tp * v
        total_v += v
    return total_pv / total_v if total_v > 0 else None

def calculate_correlation(prices_a, prices_b, window=50):
    if len(prices_a) < window + 1 or len(prices_b) < window + 1: return 0.0
    def returns(p):
        return [(p[i] - p[i-1])/p[i-1] for i in range(1, len(p)) if p[i-1] > 0]
    ra, rb = returns(prices_a[-window-1:]), returns(prices_b[-window-1:])
    n = min(len(ra), len(rb))
    if n < 20: return 0.0
    ra, rb = ra[-n:], rb[-n:]
    ma, mb = sum(ra)/n, sum(rb)/n
    num = sum((ra[i]-ma)*(rb[i]-mb) for i in range(n))
    da = math.sqrt(sum((x-ma)**2 for x in ra))
    db = math.sqrt(sum((x-mb)**2 for x in rb))
    if da == 0 or db == 0: return 0.0
    return num / (da * db)

def place_order(symbol, side, amount_usdt=None, quantity=None):
    client_oid = str(uuid.uuid4())
    if DRY_RUN:
        logger.info(f"[DRY_RUN] Simulez {side} {symbol} ${amount_usdt or quantity}")
        return {"code": "00000", "dry_run": True, "clientOid": client_oid}
    path = "/api/v2/spot/trade/place-order"
    body = {"symbol": symbol, "force": "gtc", "clientOid": client_oid}
    if side == "buy":
        body.update(side="buy", orderType="market", size=str(round(amount_usdt * 0.999, 2)))
    else:
        body.update(side="sell", orderType="market", size=str(floor_qty(symbol, quantity)))
    body_str = json.dumps(body)
    headers = get_headers("POST", path, body_str)
    result = safe_request("POST", BASE_URL + path, headers=headers, data=body_str)
    log_json("ORDER", {"symbol": symbol, "side": side, "client_oid": client_oid, "result": result})
    return result if result is not None else {"code": "error", "msg": "no response"}

def place_exchange_stop_loss(symbol, quantity, stop_price):
    """v29.6: plaseaza un ordin stop-loss REAL pe Bitget (plan order de tip
    'loss_plan'). Se declanseaza automat la exchange cand pretul atinge
    stop_price, indiferent daca botul ruleaza sau nu.
    Returneaza orderId-ul daca a reusit, altfel None."""
    if not EXCHANGE_STOP_LOSS_ENABLED or DRY_RUN:
        if DRY_RUN:
            logger.info(f"[DRY_RUN] Stop-loss exchange {symbol} qty={quantity} @ {stop_price}")
        return None
    path = "/api/v2/spot/plan/place-plan-order"
    qty = floor_qty(symbol, quantity)
    body = {
        "symbol": symbol,
        "side": "sell",
        "triggerPrice": str(round(stop_price, 8)),
        "triggerType": "mark_price",
        "orderType": "market",
        "size": str(qty),
        "planType": "amount",
        "clientOid": str(uuid.uuid4())
    }
    body_str = json.dumps(body)
    headers = get_headers("POST", path, body_str)
    result = safe_request("POST", BASE_URL + path, headers=headers, data=body_str)
    if result and result.get("code") == "00000":
        oid = result.get("data", {}).get("orderId")
        logger.info(f"🛡️ {symbol}: stop-loss REAL plasat la exchange @ ${stop_price:.6f} (id={oid})")
        return oid
    logger.warning(f"⚠️ {symbol}: nu am putut plasa stop-loss la exchange: {result}")
    return None


def cancel_exchange_stop_loss(symbol, order_id):
    """v29.6: anuleaza ordinul stop-loss de la exchange (cand inchidem pozitia
    prin alta regula: trailing, plasa de siguranta, RSI, time exit). Fara asta,
    ar ramane un ordin orfan care ar putea vinde monede pe care nu le mai avem."""
    if not order_id or DRY_RUN:
        return
    path = "/api/v2/spot/plan/cancel-plan-order"
    body = {"orderId": str(order_id), "symbol": symbol}
    body_str = json.dumps(body)
    headers = get_headers("POST", path, body_str)
    result = safe_request("POST", BASE_URL + path, headers=headers, data=body_str)
    if result and result.get("code") == "00000":
        logger.info(f"🧹 {symbol}: stop-loss de la exchange anulat (id={order_id})")
    else:
        logger.warning(f"⚠️ {symbol}: nu am putut anula stop-loss-ul de la exchange: {result}")


def get_total_equity(usdt_bal):
    total = usdt_bal
    for sym, pos in positions.items():
        price = get_current_price(sym)
        if price > 0: total += pos["quantity"] * price
    return total

def compute_stop_pct(atr, price):
    if not atr or price <= 0: return 0.025
    return max(0.012, min(0.04, 1.5 * atr / price))

def compute_trade_size(usdt_balance, total_equity, stop_pct, price, size_multiplier=1.0):
    risk_amount = total_equity * RISK_PER_TRADE * size_multiplier
    size_from_risk = risk_amount / stop_pct
    max_allowed = usdt_balance * MAX_ALLOCATION_PER_TRADE * 0.999
    return min(size_from_risk, max_allowed, usdt_balance)

def get_macro_regime():
    """v30.0: comutatorul mare. Returneaza (permis_long, detaliu_text).

    Recalculat din pretul curent, cel mult o data pe ora (cache intre timp).

    FAIL-VISIBLE, nu fail-silent: daca nu pot determina regimul, NU blochez
    tacut — pastrez ultima valoare buna, iar daca n-am avut niciodata una,
    las botul sa tranzactioneze si trag un semnal de alarma pe Telegram.
    Lectia e de la modulul de short, care a stat mort trei luni fara ca
    nimeni sa observe, pentru ca esecul lui era tacut.
    """
    global macro_regime_bull, macro_regime_checked_at, macro_regime_detail
    if not MACRO_REGIME_ENABLED:
        return True, "comutator dezactivat"
    if macro_regime_bull is not None and (time.time() - macro_regime_checked_at) < MACRO_REGIME_RECHECK_SECONDS:
        return macro_regime_bull, macro_regime_detail

    needed = MACRO_REGIME_MA_DAYS + MACRO_REGIME_FAST_SLOPE_DAYS + 1
    candles = get_candles(MACRO_REGIME_SYMBOL, "1day", needed + 20)
    closes = get_closes(candles) if candles else []

    if len(closes) < needed:
        if macro_regime_bull is not None:
            logger.warning(f"⚠️ Macro: doar {len(closes)}/{needed} lumanari zilnice — "
                           f"pastrez ultima valoare ({macro_regime_detail})")
            return macro_regime_bull, macro_regime_detail + " (date vechi)"
        logger.error(f"❌ Macro: nu pot citi lumanarile zilnice ({len(closes)}/{needed}). "
                     f"NU blochez — las botul sa mearga, dar anunt.")
        send_telegram(f"⚠️ Comutatorul macro nu poate citi datele zilnice BTC "
                      f"({len(closes)}/{needed} lumanari). Botul merge FARA filtrul macro "
                      f"pana se rezolva — verifica logurile.")
        return True, "INDISPONIBIL (fara filtru macro)"

    price = closes[-1]
    ma200 = sum(closes[-MACRO_REGIME_MA_DAYS:]) / MACRO_REGIME_MA_DAYS
    ma20_now = sum(closes[-MACRO_REGIME_FAST_MA_DAYS:]) / MACRO_REGIME_FAST_MA_DAYS
    past = closes[:-MACRO_REGIME_FAST_SLOPE_DAYS]
    ma20_past = sum(past[-MACRO_REGIME_FAST_MA_DAYS:]) / MACRO_REGIME_FAST_MA_DAYS

    above_ma200 = price > ma200 * MACRO_REGIME_TOLERANCE
    ma20_rising = ma20_now > ma20_past
    bull = above_ma200 and ma20_rising

    slope_pct = (ma20_now - ma20_past) / ma20_past * 100 if ma20_past else 0.0
    dist_pct = (price - ma200) / ma200 * 100 if ma200 else 0.0
    detail = (f"BTC ${price:,.0f} | MA200 ${ma200:,.0f} ({dist_pct:+.1f}%) "
              f"{'✅' if above_ma200 else '❌'} | MA20 {slope_pct:+.2f}%/5z "
              f"{'↗' if ma20_rising else '↘'}")

    previous = macro_regime_bull
    macro_regime_bull, macro_regime_checked_at, macro_regime_detail = bull, time.time(), detail
    if previous is not None and previous != bull:
        msg = (f"{'🟢 REGIM BULL' if bull else '🔴 REGIM BEAR'} — "
               f"{'botul poate deschide long-uri din nou' if bull else 'opresc long-urile noi'}\n{detail}")
        logger.info(msg)
        send_telegram(msg)
    else:
        logger.info(f"🌍 Macro: {'BULL' if bull else 'BEAR'} | {detail}")
    return bull, detail


def check_correlation_filter(symbol):
    if not positions: return True
    for existing_sym in positions:
        if existing_sym == symbol or existing_sym not in price_history or symbol not in price_history: continue
        corr = calculate_correlation(list(price_history[symbol]), list(price_history[existing_sym]), CORRELATION_WINDOW)
        if abs(corr) > MAX_CORRELATION:
            logger.info(f"🚫 {symbol} corelat {corr:.2f} cu {existing_sym}, sar.")
            return False
    return True

def log_trade_closed(symbol, entry, exit_price, qty, hours, reason, regime,
                      entry_strategy="?", rsi_at_entry=None, adx_at_entry=None, volume_ratio_at_entry=None):
    pnl_usd = (exit_price - entry) * qty
    pnl_pct = (exit_price - entry) / entry
    try:
        with open(TRADES_CSV, "a", newline="") as f:
            csv.writer(f).writerow([
                datetime.now().isoformat(), symbol, entry, exit_price, qty,
                round(pnl_usd,4), round(pnl_pct*100,2), round(hours,2), reason, regime,
                entry_strategy,
                rsi_at_entry if rsi_at_entry is not None else "",
                adx_at_entry if adx_at_entry is not None else "",
                round(volume_ratio_at_entry,2) if volume_ratio_at_entry is not None else ""
            ])
    except Exception as e: logger.error(f"CSV log error: {e}")

def check_and_reset_daily_pnl():
    global daily_realized_pnl, daily_pnl_date
    today = datetime.now().strftime("%Y-%m-%d")
    if daily_pnl_date != today:
        if daily_pnl_date is not None:
            logger.info(f"📅 Zi noua - reset PnL zilnic (ieri: {daily_realized_pnl:+.2f} USDT)")
        daily_pnl_date = today
        daily_realized_pnl = 0.0

def daily_drawdown_exceeded(total_equity):
    if total_equity <= 0:
        return False
    limit = -total_equity * MAX_DAILY_DRAWDOWN_PCT
    return daily_realized_pnl <= limit

def net_pnl_pct(gross_pnl_pct):
    return gross_pnl_pct - (2 * FEE_RATE_PER_SIDE)

def get_btc_health():
    candles_1h = get_candles(BTC_SYMBOL, "1h", 100)
    if not candles_1h:
        return True, "date BTC indisponibile, nu blochez"
    closes_1h = get_closes(candles_1h)
    ema50_1h = calculate_ema(closes_1h, EMA_PERIOD_TREND)
    price = get_current_price(BTC_SYMBOL)
    if price == 0 or ema50_1h is None:
        return True, "date BTC incomplete, nu blochez"
    ema_ok = price > ema50_1h * BTC_EMA_TOLERANCE
    drop_ok = True
    change = 0.0
    if len(closes_1h) > BTC_DROP_LOOKBACK_H:
        price_then = closes_1h[-(BTC_DROP_LOOKBACK_H + 1)]
        if price_then > 0:
            change = (price - price_then) / price_then
            if change <= -BTC_DROP_THRESHOLD:
                drop_ok = False
    if not ema_ok and not drop_ok:
        return False, f"BTC sub EMA1h si scazut {change*100:.1f}% in {BTC_DROP_LOOKBACK_H}h"
    if not ema_ok:
        return False, "BTC sub EMA1h"
    if not drop_ok:
        return False, f"BTC scazut {change*100:.1f}% in {BTC_DROP_LOOKBACK_H}h"
    return True, "BTC sanatos"

_fear_greed_cache = {"value": None, "label": "", "timestamp": 0}

def get_fear_greed():
    if not FEAR_GREED_ENABLED:
        return None, "", True
    now = time.time()
    if _fear_greed_cache["value"] is not None and (now - _fear_greed_cache["timestamp"]) < FEAR_GREED_CACHE_MINUTES * 60:
        v = _fear_greed_cache["value"]
        return v, _fear_greed_cache["label"], v > FEAR_GREED_EXTREME_THRESHOLD
    try:
        r = session.get("https://api.alternative.me/fng/?limit=1", timeout=REQUEST_TIMEOUT)
        if r.status_code == 200:
            data = r.json().get("data", [])
            if data:
                value = int(data[0]["value"])
                label = data[0].get("value_classification", "")
                _fear_greed_cache.update(value=value, label=label, timestamp=now)
                return value, label, value > FEAR_GREED_EXTREME_THRESHOLD
    except Exception as e:
        logger.warning(f"Fear&Greed indisponibil, ignor filtrul: {e}")
    return None, "", True

_market_cache = {"change_24h": None, "timestamp": 0}

def get_market_health():
    if not MARKET_TREND_ENABLED:
        return True, ""
    now = time.time()
    if _market_cache["change_24h"] is not None and (now - _market_cache["timestamp"]) < MARKET_TREND_CACHE_MINUTES * 60:
        change = _market_cache["change_24h"]
        ok = change > -MARKET_DROP_THRESHOLD * 100
        return ok, f"piata totala {change:+.1f}% in 24h"
    try:
        r = session.get("https://api.coingecko.com/api/v3/global", timeout=REQUEST_TIMEOUT)
        if r.status_code == 200:
            data = r.json().get("data", {})
            change = data.get("market_cap_change_percentage_24h_usd")
            if change is not None:
                _market_cache.update(change_24h=change, timestamp=now)
                ok = change > -MARKET_DROP_THRESHOLD * 100
                return ok, f"piata totala {change:+.1f}% in 24h"
    except Exception as e:
        logger.warning(f"Piata generala indisponibila, ignor filtrul: {e}")
    return True, ""


def set_futures_leverage(symbol):
    if symbol in _futures_leverage_set:
        return True
    path = "/api/v2/mix/account/set-margin-mode"
    body = {"symbol": symbol, "productType": FUTURES_PRODUCT_TYPE,
            "marginCoin": FUTURES_MARGIN_COIN, "marginMode": FUTURES_MARGIN_MODE}
    body_str = json.dumps(body)
    headers = get_headers("POST", path, body_str)
    safe_request("POST", BASE_URL + path, headers=headers, data=body_str)

    path = "/api/v2/mix/account/set-leverage"
    body = {"symbol": symbol, "productType": FUTURES_PRODUCT_TYPE,
            "marginCoin": FUTURES_MARGIN_COIN, "leverage": str(FUTURES_LEVERAGE), "holdSide": "short"}
    body_str = json.dumps(body)
    headers = get_headers("POST", path, body_str)
    result = safe_request("POST", BASE_URL + path, headers=headers, data=body_str)
    if result and result.get("code") == "00000":
        _futures_leverage_set.add(symbol)
        return True
    return False

def place_futures_order(symbol, side, trade_side, size):
    client_oid = str(uuid.uuid4())
    if DRY_RUN:
        logger.info(f"[DRY_RUN] Futures {side} {trade_side} {symbol} size={size}")
        return {"code": "00000", "dry_run": True, "clientOid": client_oid}
    path = "/api/v2/mix/order/place-order"
    body = {
        "symbol": symbol, "productType": FUTURES_PRODUCT_TYPE, "marginMode": FUTURES_MARGIN_MODE,
        "marginCoin": FUTURES_MARGIN_COIN, "size": str(size), "side": side, "tradeSide": trade_side,
        "orderType": "market", "force": "gtc", "clientOid": client_oid
    }
    body_str = json.dumps(body)
    headers = get_headers("POST", path, body_str)
    result = safe_request("POST", BASE_URL + path, headers=headers, data=body_str)
    log_json("FUTURES_ORDER", {"symbol": symbol, "side": side, "tradeSide": trade_side, "size": size, "result": result})
    return result if result is not None else {"code": "error", "msg": "no response"}

def get_futures_balance():
    if DRY_RUN:
        return virtual_balance if virtual_balance is not None else 0.0
    path = "/api/v2/mix/account/account"
    full_path = f"{path}?symbol=BTCUSDT&productType={FUTURES_PRODUCT_TYPE}&marginCoin={FUTURES_MARGIN_COIN}"
    headers = get_headers("GET", full_path)
    data = safe_request("GET", BASE_URL + full_path, headers=headers)
    if data and data.get("code") == "00000":
        d = data.get("data", {})
        return float(d.get("available", 0.0))
    return 0.0

def compute_futures_size(total_equity, price, stop_pct):
    if total_equity <= 0 or stop_pct <= 0 or price <= 0:
        return 0.0
    risk_amount = total_equity * RISK_PER_TRADE * 0.8
    size_from_risk = (risk_amount / stop_pct) / price
    max_notional = total_equity * MAX_FUTURES_EXPOSURE_PCT
    size_from_exposure = max_notional / price
    size = min(size_from_risk, size_from_exposure)
    return math.floor(size * 1000) / 1000

def check_and_manage_futures_shorts(total_equity, btc_healthy):
    global futures_positions
    if not FUTURES_ENABLED:
        return
    for symbol in FUTURES_SYMBOLS:
        try:
            candles_15m = get_candles(symbol, "15min", 100)
            if not candles_15m or len(candles_15m) < 30:
                continue
            closes = get_closes(candles_15m)
            highs = get_highs(candles_15m)
            lows = get_lows(candles_15m)
            opens = get_opens(candles_15m)
            volumes = get_volumes(candles_15m)
            rsi_15m = calculate_rsi_ema(closes, RSI_PERIOD)
            adx_short = calculate_adx(highs, lows, closes, ADX_PERIOD)
            price = get_current_price(symbol)
            if price <= 0:
                continue

            if symbol in futures_positions:
                pos = futures_positions[symbol]
                entry = pos["price"]
                pos["peak"] = min(pos.get("peak", entry), price)
                pnl_pct = (entry - price) / entry
                peak_pnl = (entry - pos["peak"]) / entry
                rise_from_peak = (price - pos["peak"]) / pos["peak"] if pos["peak"] > 0 else 0
                stop_pct = pos.get("stop_pct", 0.025)
                trailing_distance_s = compute_trailing_distance(adx_short)
                should_close, reason = False, ""

                # v29.5: plase proportionale cu stop_pct al acestei pozitii
                for trig_ratio, floor_ratio in PROTECTED_STOP_RATIOS:
                    trig = stop_pct * trig_ratio
                    # v29.7: aceeasi podea minima ca la long
                    floor = min(max(stop_pct * floor_ratio, PROTECTED_STOP_MIN_FLOOR), trig * 0.75)
                    if pnl_pct >= trig and (pos.get("protected_floor") is None or floor > pos["protected_floor"]):
                        pos["protected_floor"] = floor
                        pos["breakeven_activated"] = True
                        save_state()
                        send_telegram(f"🔒 {symbol} SHORT: Stop protejat la +{floor*100:.2f}% (PnL curent +{pnl_pct*100:.1f}%, stop={stop_pct*100:.1f}%)")

                protected_floor_s = pos.get("protected_floor")

                if pnl_pct <= -stop_pct:
                    should_close, reason = True, f"🛑 SL short {pnl_pct*100:.1f}%"
                elif protected_floor_s is not None and pnl_pct <= protected_floor_s:
                    should_close, reason = True, f"🔒 Stop protejat short la +{protected_floor_s*100:.2f}% (PnL: {pnl_pct*100:+.1f}%)"
                elif peak_pnl >= TRAILING_TRIGGER and rise_from_peak >= trailing_distance_s:
                    should_close, reason = True, f"📉 Trailing short (varf +{peak_pnl*100:.1f}%, dist:{trailing_distance_s*100:.1f}%)"
                elif rsi_15m < 30 and pnl_pct > 0.006:  # v29.7: 0.005 -> 0.006 (+0.4% net)
                    should_close, reason = True, f"📊 RSI supravandut {rsi_15m}"

                opened_dt = datetime.fromisoformat(pos["opened_at"])
                hours_held = (datetime.now() - opened_dt).total_seconds() / 3600
                if hours_held >= MAX_HOLD_HOURS:
                    should_close, reason = True, f"⏰ Time exit short ({hours_held:.1f}h)"

                if should_close:
                    size = pos["quantity"]
                    result = place_futures_order(symbol, side="sell", trade_side="close", size=size)
                    if result.get("code") == "00000":
                        net_pct = net_pnl_pct(pnl_pct)
                        msg = (f"🟢 SHORT CLOSE {symbol}\n{reason}\n"
                               f"PnL: {pnl_pct*100:+.1f}% net ~{net_pct*100:+.1f}%\n"
                               f"{'🧪 SIM' if DRY_RUN else '💰 REAL'}")
                        logger.info(msg)
                        send_telegram(msg)

                        trend_still_bearish = (REENTRY_ENABLED and "Trailing" in reason
                                                and adx_short and adx_short > REENTRY_ADX_MIN)
                        if trend_still_bearish:
                            reentry_armed_short[symbol] = time.time() + REENTRY_WINDOW_MINUTES * 60
                            logger.info(f"🔄 {symbol} SHORT: iesire prin trailing, trend inca puternic (ADX={adx_short}) — re-intrare armata {REENTRY_WINDOW_MINUTES}min.")

                        del futures_positions[symbol]
                        save_state()
                continue

            if bot_paused or len(futures_positions) >= MAX_FUTURES_POSITIONS:
                continue
            if symbol in positions:
                continue
            # v29.9: inainte era `if not btc_healthy and symbol != "BTCUSDT": continue`,
            # adica shorturile pe ETH/SOL erau blocate exact cand BTC cadea sub EMA50 —
            # fix momentul in care un short ar trebui sa lucreze. Filtrul fusese copiat
            # din logica de long, unde are sens; pe short e pe dos.
            # Inlocuit cu oglinda filtrului de long: nu deschidem short daca EMA50 a
            # monedei URCA. Aceeasi functie, aceleasi date deja aduse, niciun prag nou.
            ema_slope_s = calculate_ema_slope(closes, EMA_PERIOD_TREND, EMA_SLOPE_LOOKBACK)
            if ema_slope_s is not None and ema_slope_s > EMA_SLOPE_MIN:
                logger.info(f"⏸️ {symbol} SHORT: nu deschid — EMA50 urca ({ema_slope_s*100:+.2f}%)")
                continue

            recent_low = min(lows[-(SHORT_BREAKOUT_LOOKBACK + 1):-1])
            breakdown_ok = price < recent_low * (1 - SHORT_BREAKOUT_MARGIN)
            rsi_ok = SHORT_RSI_MIN < rsi_15m < SHORT_RSI_MAX
            red_ok = True
            if SHORT_REQUIRES_RED_CANDLE and len(opens) >= 2:
                red_ok = closes[-2] < opens[-2]
            breakdown_signal = breakdown_ok and rsi_ok and red_ok

            short_cont_ok = False
            if (SHORT_CONTINUATION_ENABLED and len(lows) > SHORT_CONTINUATION_BOUNCE_LOOKBACK):
                sc_trend_ok = adx_short and adx_short > SHORT_CONTINUATION_ADX_MIN
                recent_low_sc = min(lows[-(SHORT_CONTINUATION_BOUNCE_LOOKBACK + 1):-1])
                bounce_pct = (price - recent_low_sc) / recent_low_sc if recent_low_sc > 0 else 0
                bounce_ok = SHORT_CONTINUATION_BOUNCE_MIN <= bounce_pct <= SHORT_CONTINUATION_BOUNCE_MAX
                sc_rsi_ok = SHORT_CONTINUATION_RSI_MIN < rsi_15m < SHORT_CONTINUATION_RSI_MAX
                sc_red_ok = True
                if SHORT_CONTINUATION_REQUIRES_RED_CANDLE and len(opens) >= 2:
                    sc_red_ok = closes[-2] < opens[-2]
                short_cont_ok = sc_trend_ok and bounce_ok and sc_rsi_ok and sc_red_ok

            reentry_ok_s = False
            if REENTRY_ENABLED and symbol in reentry_armed_short:
                if time.time() < reentry_armed_short[symbol]:
                    reentry_ok_s = adx_short and adx_short > REENTRY_ADX_MIN
                if not reentry_ok_s:
                    del reentry_armed_short[symbol]

            entry_signal = breakdown_signal or short_cont_ok or reentry_ok_s

            if entry_signal:
                if breakdown_signal and not short_cont_ok and not reentry_ok_s and len(volumes) >= 22:
                    last_vol = volumes[-2]
                    avg_vol = sum(volumes[-21:-1]) / 20
                    if avg_vol > 0 and last_vol < avg_vol * 0.9:
                        entry_signal = False

            if entry_signal:
                if reentry_ok_s:
                    entry_strategy_s = "trend-reentry"
                elif short_cont_ok and not breakdown_signal:
                    entry_strategy_s = "short-continuation"
                else:
                    entry_strategy_s = "short-breakdown"

                set_futures_leverage(symbol)
                atr = calculate_atr(highs, lows, closes, ATR_PERIOD)
                stop_pct = compute_stop_pct(atr, price)
                size = compute_futures_size(total_equity, price, stop_pct)

                if size * price < MIN_FUTURES_TRADE_USDT:
                    continue

                result = place_futures_order(symbol, side="sell", trade_side="open", size=size)
                if result.get("code") == "00000":
                    futures_positions[symbol] = {
                        "price": price, "quantity": size, "peak": price,
                        "opened_at": datetime.now().isoformat(),
                        "breakeven_activated": False, "protected_floor": None, "stop_pct": stop_pct,
                        "entry_strategy": entry_strategy_s
                    }
                    reentry_armed_short.pop(symbol, None)
                    save_state()
                    msg = (f"🔴 SHORT OPEN {symbol} {entry_strategy_s}\n"
                           f"Size: {size} @ ${price:.4f} | {FUTURES_LEVERAGE}x Izolat\n"
                           f"RSI={rsi_15m}, ADX={adx_short} | Stop={stop_pct*100:.1f}%\n"
                           f"{'🧪 SIM' if DRY_RUN else '💰 REAL'}")
                    logger.info(msg)
                    send_telegram(msg)
        except Exception as e:
            logger.error(f"❌ Eroare futures {symbol}: {e}")

def run_bot():
    global virtual_balance, daily_realized_pnl, daily_pnl_date, bot_start_time, block_stats_since
    bot_start_time = time.time()
    mode = "🧪 DRY RUN" if DRY_RUN else "💰 LIVE"
    load_symbol_precision()
    load_state()

    if block_stats_since is None:
        block_stats_since = datetime.now().strftime("%d.%m %H:%M")

    if DRY_RUN and virtual_balance is None:
        real_start = get_total_equity_bypass_dryrun()
        virtual_balance = real_start if real_start > 0 else 1000.0

    balance_display = f"${virtual_balance:.2f}" if DRY_RUN else "real (din cont)"

    start_msg = (f"🤖 Bot v{__version__} ({'Spot Long + Futures Short' if FUTURES_ENABLED else 'doar Spot Long'}) pornit! Mod: {mode}\n"
                 f"Balance start: {balance_display}\n"
                 f"💾 Date salvate în: {DATA_DIR}{' ✅ persistent' if DATA_DIR != '.' else ' ⚠️ EFEMER - se pierde la redeploy!'}\n"
                 f"🔧 v30.0 NOU — COMUTATORUL MACRO:\n"
                 f"• Botul nu mai deschide long-uri cand piata mare e in scadere.\n"
                 f"  Doua conditii, amandoua pe BTC zilnic, recalculate la fiecare ora:\n"
                 f"  (1) pretul peste media de {MACRO_REGIME_MA_DAYS} zile — structura bull;\n"
                 f"  (2) media de {MACRO_REGIME_FAST_MA_DAYS} zile in CRESTERE fata de acum\n  {MACRO_REGIME_FAST_SLOPE_DAYS} zile — directia de acum.\n"
                 f"• Pozitiile deja deschise nu sunt afectate: stop, trailing si plasele\n"
                 f"  functioneaza normal. Comutatorul opreste doar INTRARILE.\n"
                 f"• Primesti mesaj cand regimul se schimba, in ambele sensuri.\n"
                 f"• Daca datele zilnice nu pot fi citite, botul NU se blocheaza tacut:\n"
                 f"  merge fara filtru si te anunta. (Lectia modulului de short.)\n"
                 f"• Vezi oricand starea cu /status.\n"
                 f"🔧 v29.10 — SHORT OPRIT:\n"
                 f"• Modulul de futures short e dezactivat. A stat pornit din august si nu a\n"
                 f"  deschis niciodata o pozitie, nici in caderea BTC de la ~$83.000 la ~$60.000.\n"
                 f"• Trei defecte in lant, toate tacute: conditia principala se auto-anula\n"
                 f"  (cerea pret in minim nou SI RSI>55 simultan), marimea cadea sub minimul\n"
                 f"  de $10, iar rotunjirea la 3 zecimale facea pozitiile BTC exact zero.\n"
                 f"• Peste toate: minimele reale Bitget depasesc bugetul de expunere la un\n"
                 f"  cont de marimea asta. Reparam si repornim cand creste contul.\n"
                 f"• Detaliile complete sunt in comentariul de deasupra FUTURES_ENABLED.\n"
                 f"🔧 v29.9 — pragul ADX scos:\n"
                 f"• Mean-reversion intra acum DOAR daca EMA50 urca, indiferent de ADX.\n"
                 f"  Pragul de 30 din v29.8 nu s-a declansat practic niciodata: din 8\n"
                 f"  tranzactii (29 nov-3 dec) o singura una a fost peste el, iar toate\n"
                 f"  cele 5 pierderi au venit pe sub, cu ADX intre 19.87 si 28.48.\n"
                 f"• SHORT: scos filtrul care bloca ETH/SOL cand BTC era sub EMA50 —\n"
                 f"  adica fix cand un short trebuia sa lucreze. Inlocuit cu oglinda\n"
                 f"  filtrului de long: nu deschid short daca EMA50 a monedei urca.\n"
                 f"🔧 v29.8 — FILTRU DE DIRECTIE (nu mai prinde cutitul care cade):\n"
                 f"• Panta EMA50 ({EMA_SLOPE_LOOKBACK} lumanari in urma), nu doar pozitia pretului.\n"
                 f"• Mean-reversion cere pretul CHIAR peste EMA50 (toleranta 1.5% → 0%).\n"
                 f"🔧 v29.7 — FIX pe stopul protejat:\n"
                 f"• Plasa se armeaza acum la 100% din stop (nu 50%) si sta la 40% din stop,\n"
                 f"  minim +{PROTECTED_STOP_MIN_FLOOR*100:.1f}% brut. Inainte distanta prag→podea era 0.2×stop\n"
                 f"  (0.24% la un stop de 1.2%) = zgomot, si orice castig era taiat la +$0.01.\n"
                 f"• Trepte noi: 1.0×stop→40%, 1.8×stop→100%, 2.6×stop→180%.\n"
                 f"• Nicio iesire in afara stopului dur sub +0.4% net (era +0.2%).\n"
                 f"🔧 v29.6:\n"
                 f"• STOP-LOSS REAL la exchange: imediat dupa fiecare cumparare, botul plaseaza\n"
                 f"  un ordin stop-loss direct pe Bitget. Se declanseaza AUTOMAT si INSTANT,\n"
                 f"  chiar daca botul e oprit sau intarziat. Motiv: BGB a iesit la -2.5% desi\n"
                 f"  stopul era 1.2% — pretul trecuse sub prag intre doua verificari.\n"
                 f"• Ciclul de verificare redus 120s → {LOOP_INTERVAL}s, ca sa reactioneze mai rapid.\n"
                 f"🔧 v29.5: Plase de siguranta PROPORTIONALE cu stop-loss-ul fiecarei tranzactii\n"
                 f"   (50% din stop → protejeaza 30%; 100% din stop → protejeaza 60%).\n"
                 f"   + fix resturi BTC/ETH (vinde balanta reala, nu doar cantitatea urmarita intern).\n"
                 f"🔧 v29.4: Plase in trepte, trailing dinamic (ADX), re-intrare automata (long+short),\n"
                 f"   Short-Continuation (oglinda short a Trend Continuation).\n"
                 f"🔧 v29.3: Stop protejat de baza pornea la +0.5% (acum inlocuit de sistemul proportional).\n"
                 f"🔧 v29.2: RSI_MOMENTUM_1H_MAX urcat 68→{RSI_MOMENTUM_1H_MAX} — momentum-ul nu mai e blocat de RSI 1h saturat pe rally-uri.\n"
                 f"🔧 v29: Rate limiter, circuit breaker, health server (port {HEALTH_PORT}) pentru Northflank.\n"
                 f"🔧 v29.1: Trend Continuation — doar BTC/ETH, cumpara pe mic pullback (0.3-2%)\n"
                 f"   in trend puternic (ADX>{TREND_CONTINUATION_ADX_MIN}), fara banda RSI ingusta a momentum-ului.\n"
                 f"🔧 v29: Futures short — {'ACTIV ' + str(FUTURES_LEVERAGE) + 'x Izolat pe ' + ', '.join(FUTURES_SYMBOLS) if FUTURES_ENABLED else 'OPRIT din v29.10'}.\n"
                 f"   Long ramane pe Spot, Short pe Futures — fara conflict intre ele.\n"
                 f"🔧 v27.1: trades.csv salveaza si RSI/ADX/volum de la INTRARE pentru backtesting.\n"
                 f"🔧 v27: Alocare max/tranzactie {MAX_ALLOCATION_PER_TRADE*100:.0f}%, expunere totala max {MAX_TOTAL_EXPOSURE_PCT*100:.0f}%.\n"
                 f"🔧 v26: Time exit la {MAX_HOLD_HOURS}h (7 zile).\n"
                 f"🔧 v24: RSI formula Wilder, candele sortate cronologic, momentum cere candela verde.\n"
                 f"🔧 v23: RSI>70 inchide pozitia DOAR daca e pe profit net (min +{RSI_SELL_MIN_NET_PROFIT*100:.1f}%).\n"
                 f"Comenzi: /pause /resume /status /stats /resetstats\n"
                 f"Risc 2% | Long max {MAX_CONCURRENT_POSITIONS}{' | Short max ' + str(MAX_FUTURES_POSITIONS) if FUTURES_ENABLED else ''}\n"
                 f"Monitorizez Spot: {', '.join(SYMBOLS)}")
    logger.info(start_msg)
    send_telegram(start_msg)

    while True:
        try:
            update_heartbeat("ok", {"loop": "start"})
            check_telegram_commands()
            check_and_reset_daily_pnl()
            usdt_balance = get_spot_balance("USDT")
            total_equity = get_total_equity(usdt_balance)

            dd_blocked = daily_drawdown_exceeded(total_equity)
            logger.info(f"💰 USDT: ${usdt_balance:.2f} | Equity: ${total_equity:.2f} | "
                       f"Long: {len(positions)}/{MAX_CONCURRENT_POSITIONS} | "
                       f"Short: {len(futures_positions)}/{MAX_FUTURES_POSITIONS} | "
                       f"PnL azi: {daily_realized_pnl:+.2f} USDT{' | 🛑 DAILY DRAWDOWN ATINS' if dd_blocked else ''}"
                       f"{' | ⏸️ PAUZAT' if bot_paused else ''}")

            for sym in SYMBOLS:
                p = get_current_price(sym)
                if p > 0:
                    if sym not in price_history: price_history[sym] = deque(maxlen=CORRELATION_WINDOW*2)
                    price_history[sym].append(p)

            btc_healthy, btc_reason = get_btc_health()
            if not btc_healthy:
                logger.info(f"🚫 Filtru BTC activ: {btc_reason} — nu cumpar niciun altcoin in acest ciclu.")

            # v30.0: comutatorul macro — se evalueaza o data pe ciclu, se aplica
            # tuturor monedelor. Blocheaza DOAR intrarile; pozitiile deschise
            # trec mai jos prin gestionarea normala (stop, trailing, plase).
            macro_ok, macro_detail = get_macro_regime()
            if not macro_ok:
                logger.info(f"🔴 REGIM BEAR — nu deschid long-uri noi. {macro_detail}")

            fg_value, fg_label, fg_ok = get_fear_greed()
            if fg_value is not None:
                logger.info(f"😨 Fear&Greed: {fg_value} ({fg_label}){' — FRICA EXTREMA, precautie la buy' if not fg_ok else ''}")

            mkt_ok, mkt_reason = get_market_health()
            if not mkt_ok:
                logger.info(f"🚫 Piata generala slaba: {mkt_reason} — precautie la buy-uri noi.")

            for symbol in SYMBOLS:
                try:
                    coin = symbol.replace("USDT", "")
                    candles_15m = get_candles(symbol, "15min", 150)
                    candles_1h = get_candles(symbol, "1h", 100)
                    candles_4h = get_candles(symbol, "4h", 100)

                    if not candles_15m or not candles_1h or not candles_4h: continue

                    closes_15m, closes_1h, closes_4h = get_closes(candles_15m), get_closes(candles_1h), get_closes(candles_4h)
                    highs_1h, lows_1h, volumes_15m = get_highs(candles_1h), get_lows(candles_1h), get_volumes(candles_15m)
                    highs_15m = get_highs(candles_15m)

                    rsi_15m = calculate_rsi_ema(closes_15m, RSI_PERIOD)
                    rsi_1h = calculate_rsi_ema(closes_1h, RSI_PERIOD)
                    ema50_1h = calculate_ema(closes_1h, EMA_PERIOD_TREND)
                    ema50_4h = calculate_ema(closes_4h, EMA_PERIOD_MACRO)
                    vwap = calculate_vwap(candles_15m)
                    atr = calculate_atr(highs_1h, lows_1h, closes_1h, ATR_PERIOD)
                    adx = calculate_adx(highs_1h, lows_1h, closes_1h, ADX_PERIOD)
                    price = get_current_price(symbol)

                    if price == 0 or ema50_1h is None or ema50_4h is None: continue

                    macro_uptrend = price > ema50_4h * EMA_TOLERANCE
                    ema_ok = price > ema50_1h * EMA_TOLERANCE
                    # v29.8: directia EMA50, nu doar pozitia pretului fata de ea
                    ema_slope_1h = calculate_ema_slope(closes_1h, EMA_PERIOD_TREND, EMA_SLOPE_LOOKBACK)
                    ema_rising = ema_slope_1h is not None and ema_slope_1h > EMA_SLOPE_MIN
                    regime = "TREND" if adx and adx > ADX_TREND_THRESHOLD else "RANGE"

                    if len(volumes_15m) >= 22:
                        last_closed_volume = volumes_15m[-2]
                        avg_volume = sum(volumes_15m[-21:-1]) / 20
                    else:
                        last_closed_volume, avg_volume = 0, 0
                    volume_ok = last_closed_volume > avg_volume * MIN_VOLUME_RATIO if avg_volume > 0 else False

                    opens_15m = get_opens(candles_15m)
                    last_candle_green = (len(opens_15m) >= 2 and len(closes_15m) >= 2
                                         and closes_15m[-2] > opens_15m[-2])

                    spread = get_spread(symbol)
                    spread_ok = spread < MAX_SPREAD_PCT

                    logger.info(f"📊 {symbol} | ${price:.4f} | RSI:{rsi_15m}/{rsi_1h} | Macro:{'✅' if macro_uptrend else '❌'} | "
                                f"Regime:{regime}(ADX {adx}) | EMA50:{'↗' if ema_rising else '↘'}"
                                f"{(ema_slope_1h*100):+.2f}% | "
                                f"Vol:{last_closed_volume/avg_volume if avg_volume else 0:.2f}x"
                                if ema_slope_1h is not None else
                                f"Regime:{regime}(ADX {adx}) | EMA50:? | "
                                f"Vol:{last_closed_volume/avg_volume if avg_volume else 0:.2f}x")

                    if symbol not in positions:
                        if len(positions) >= MAX_CONCURRENT_POSITIONS: continue
                        in_cooldown = symbol in last_sell_time and (time.time() - last_sell_time[symbol]) / 60 < COOLDOWN_MINUTES
                        corr_ok = check_correlation_filter(symbol)
                        regime_ok = (regime == "TREND") if REQUIRE_TREND_REGIME else True
                        size_multiplier = 1.0 if regime == "TREND" else RANGE_SIZE_MULTIPLIER

                        # v29.9: conditia de directie e acum NECONDITIONATA.
                        # v29.8 avea: if regime == "TREND" and adx > MEAN_REV_BLOCK_ADX,
                        # iar pragul de 30 a lasat sa treaca toate cele 5 pierderi din
                        # decembrie (ADX 19.87-28.48). Daca EMA50 nu urca, nu cumparam
                        # dipul — oricat de linistit ar parea ADX-ul.
                        mean_rev_rsi_ok = rsi_15m < RSI_BUY_15M and RSI_MIN_1H < rsi_1h < RSI_MAX_1H
                        mean_rev_ema_ok = price > ema50_1h * MEAN_REV_EMA_TOLERANCE
                        mean_rev_trend_ok = ema_rising
                        mean_rev_vwap_ok = price < vwap * 1.01 if vwap else True
                        mean_rev_ok = (mean_rev_rsi_ok and mean_rev_vwap_ok
                                       and mean_rev_ema_ok and mean_rev_trend_ok)

                        momentum_ok = False
                        if MOMENTUM_ENABLED and len(highs_15m) > MOMENTUM_BREAKOUT_LOOKBACK:
                            if regime == "RANGE" and not ALLOW_MOMENTUM_IN_RANGE:
                                momentum_ok = False
                            else:
                                recent_high = max(highs_15m[-(MOMENTUM_BREAKOUT_LOOKBACK + 1):-1])
                                breakout_ok = price > recent_high * (1 + MOMENTUM_BREAKOUT_MARGIN)
                                momentum_rsi_ok = (RSI_MOMENTUM_MIN < rsi_15m < RSI_MOMENTUM_MAX
                                                    and RSI_MOMENTUM_1H_MIN < rsi_1h < RSI_MOMENTUM_1H_MAX)
                                green_ok = last_candle_green or not MOMENTUM_REQUIRES_GREEN_CANDLE
                                momentum_ok = breakout_ok and momentum_rsi_ok and green_ok

                        trend_cont_ok = False
                        if (TREND_CONTINUATION_ENABLED and symbol in TREND_CONTINUATION_SYMBOLS
                                and len(highs_15m) > TREND_CONTINUATION_PULLBACK_LOOKBACK):
                            tc_trend_ok = macro_uptrend and ema_ok and adx and adx > TREND_CONTINUATION_ADX_MIN
                            recent_high_tc = max(highs_15m[-(TREND_CONTINUATION_PULLBACK_LOOKBACK + 1):-1])
                            pullback_pct = (recent_high_tc - price) / recent_high_tc if recent_high_tc > 0 else 0
                            pullback_ok = TREND_CONTINUATION_PULLBACK_MIN <= pullback_pct <= TREND_CONTINUATION_PULLBACK_MAX
                            tc_rsi_ok = TREND_CONTINUATION_RSI_MIN < rsi_15m < TREND_CONTINUATION_RSI_MAX
                            tc_green_ok = last_candle_green or not TREND_CONTINUATION_REQUIRES_GREEN_CANDLE
                            trend_cont_ok = tc_trend_ok and pullback_ok and tc_rsi_ok and tc_green_ok

                        reentry_ok = False
                        if REENTRY_ENABLED and symbol in reentry_armed:
                            if time.time() < reentry_armed[symbol]:
                                reentry_ok = macro_uptrend and ema_ok and adx and adx > REENTRY_ADX_MIN
                            if not reentry_ok:
                                del reentry_armed[symbol]

                        entry_ok = mean_rev_ok or momentum_ok or trend_cont_ok or reentry_ok
                        if reentry_ok:
                            entry_strategy = "trend-reentry"
                        elif momentum_ok and not mean_rev_ok and not trend_cont_ok:
                            entry_strategy = "momentum"
                        elif trend_cont_ok and not mean_rev_ok and not momentum_ok:
                            entry_strategy = "trend-continuation"
                        else:
                            entry_strategy = "mean-reversion"

                        in_cooldown = in_cooldown and not reentry_ok

                        all_ok = (not bot_paused and not dd_blocked and btc_healthy and fg_ok and mkt_ok
                                  and macro_ok and macro_uptrend and ema_ok and not in_cooldown
                                  and volume_ok and spread_ok and corr_ok and regime_ok and entry_ok)

                        if not all_ok:
                            blocked = []
                            if bot_paused: blocked.append("PAUZAT-manual")
                            if dd_blocked: blocked.append("daily-drawdown")
                            if not btc_healthy: blocked.append("BTC")
                            if not macro_ok: blocked.append("REGIM-BEAR-macro")
                            if not fg_ok: blocked.append("FearGreed")
                            if not mkt_ok: blocked.append("piata-generala")
                            if not macro_uptrend: blocked.append("macro4h")
                            if not ema_ok: blocked.append("EMA1h")
                            if in_cooldown: blocked.append("cooldown")
                            if not entry_ok: blocked.append("semnal-intrare")
                            # v29.8: motiv separat, ca sa vedem in /stats cat de des
                            # ne salveaza filtrul de directie
                            if not entry_ok and not mean_rev_trend_ok:
                                blocked.append("cutit-care-cade(ADX+EMA)")
                            if not entry_ok and mean_rev_trend_ok and not mean_rev_ema_ok:
                                blocked.append("sub-EMA50")
                            if not volume_ok: blocked.append("volum")
                            if not spread_ok: blocked.append("spread")
                            if not corr_ok: blocked.append("corelatie")
                            if not regime_ok: blocked.append("regim-RANGE")
                            for b in blocked:
                                block_stats[b] = block_stats.get(b, 0) + 1
                            if blocked:
                                logger.info(f"⏸️ {symbol}: nu cumpar — blocat de: {', '.join(blocked)}")

                        if all_ok:
                            stop_pct = compute_stop_pct(atr, price)
                            trade_amount = compute_trade_size(usdt_balance, total_equity, stop_pct, price, size_multiplier)

                            current_exposure = max(0.0, total_equity - usdt_balance)
                            max_exposure_allowed = total_equity * MAX_TOTAL_EXPOSURE_PCT
                            room_left = max(0.0, max_exposure_allowed - current_exposure)
                            if trade_amount > room_left:
                                trade_amount = room_left
                                logger.info(f"⚠️ {symbol}: sizing redus la ${trade_amount:.2f} din cauza limitei de expunere globala ({MAX_TOTAL_EXPOSURE_PCT*100:.0f}%)")

                            if trade_amount >= MIN_TRADE_USDT:
                                balance_before = 0.0 if DRY_RUN else get_spot_balance(coin)
                                result = place_order(symbol, "buy", amount_usdt=trade_amount)
                                if result.get("code") == "00000":
                                    if DRY_RUN:
                                        real_qty = (trade_amount * 0.999) / price
                                        virtual_balance -= trade_amount
                                    else:
                                        time.sleep(1.5)
                                        balance_after = get_spot_balance(coin)
                                        real_qty = balance_after - balance_before
                                        if real_qty <= 0:
                                            real_qty = (trade_amount * 0.999) / price

                                    volume_ratio_entry = (last_closed_volume / avg_volume) if avg_volume else None
                                    positions[symbol] = {
                                        "price": price, "quantity": real_qty, "peak": price,
                                        "opened_at": datetime.now().isoformat(),
                                        "breakeven_activated": False, "partial_sold": False,
                                        "protected_floor": None,
                                        "stop_pct": stop_pct, "entry_strategy": entry_strategy,
                                        "regime": regime,
                                        "rsi_at_entry": rsi_15m, "adx_at_entry": adx,
                                        "volume_ratio_at_entry": volume_ratio_entry
                                    }
                                    # v29.6: plasam imediat stop-loss REAL la exchange, ca sa
                                    # fim protejati chiar daca botul e oprit sau intarziat.
                                    sl_price = price * (1 - stop_pct)
                                    sl_id = place_exchange_stop_loss(symbol, real_qty, sl_price)
                                    positions[symbol]["exchange_sl_id"] = sl_id
                                    reentry_armed.pop(symbol, None)
                                    save_state()
                                    strat_emoji = "🚀" if entry_strategy == "momentum" else "🔻"
                                    size_note = f" (poziție {size_multiplier*100:.0f}% - regim {regime})" if size_multiplier < 1.0 else ""
                                    msg = (f"🟢 BUY {symbol} {strat_emoji} {entry_strategy}\n💵 ${trade_amount:.2f} la ${price:.4f}{size_note}\n"
                                           f"📊 RSI={rsi_15m}, ADX={adx}, Regim={regime}, Stop={stop_pct*100:.1f}%\n"
                                           f"{'🧪 SIM' if DRY_RUN else '💰 REAL'}")
                                    logger.info(msg); send_telegram(msg)
                                    usdt_balance -= trade_amount
                                else:
                                    logger.error(f"❌ Eroare BUY: {result}")
                                    send_telegram(f"❌ Eroare BUY {symbol}: {result.get('msg', 'necunoscut')}")
                    else:
                        pos = positions[symbol]
                        entry = pos["price"]

                        # v29.6: verificam daca stop-loss-ul de la exchange s-a declansat singur
                        # (pozitia a fost vanduta automat de Bitget, fara ca botul sa stie).
                        # Fara asta, botul ar crede in continuare ca are pozitia si ar incerca
                        # sa o gestioneze/vanda la infinit.
                        if not DRY_RUN and pos.get("exchange_sl_id"):
                            real_coin_bal = get_spot_balance(coin)
                            if real_coin_bal * price < MIN_TRADE_USDT * 0.5:
                                exit_price_est = entry * (1 - pos.get("stop_pct", 0.025))
                                pnl_est = -pos.get("stop_pct", 0.025)
                                net_usd_est = (exit_price_est - entry) * pos["quantity"] - (entry * pos["quantity"] + exit_price_est * pos["quantity"]) * FEE_RATE_PER_SIDE
                                daily_realized_pnl += net_usd_est
                                opened_dt = datetime.fromisoformat(pos["opened_at"])
                                hours_held = (datetime.now() - opened_dt).total_seconds() / 3600
                                msg = (f"🛡️ {symbol}: STOP-LOSS EXCHANGE declansat automat\n"
                                       f"Pozitia a fost inchisa de Bitget la ~${exit_price_est:.6f} "
                                       f"({pnl_est*100:.1f}%, est. ${net_usd_est:+.2f})\n"
                                       f"📅 PnL azi: {daily_realized_pnl:+.2f} USDT")
                                logger.info(msg); send_telegram(msg)
                                log_trade_closed(symbol, entry, exit_price_est, pos["quantity"], hours_held,
                                                 "🛡️ SL exchange (automat)", pos.get("regime", "?"),
                                                 entry_strategy=pos.get("entry_strategy", "?"),
                                                 rsi_at_entry=pos.get("rsi_at_entry"),
                                                 adx_at_entry=pos.get("adx_at_entry"),
                                                 volume_ratio_at_entry=pos.get("volume_ratio_at_entry"))
                                last_sell_time[symbol] = time.time()
                                del positions[symbol]
                                save_state()
                                continue

                        pos["peak"] = max(pos["peak"], price)
                        pnl_pct = (price - entry) / entry
                        peak_pnl = (pos["peak"] - entry) / entry
                        drop_from_peak = (pos["peak"] - price) / pos["peak"] if pos["peak"] > 0 else 0
                        stop_pct = pos.get("stop_pct", 0.025)
                        trailing_distance = compute_trailing_distance(adx)

                        # v29.5: plase proportionale cu stop_pct al ACESTEI pozitii —
                        # inainte erau praguri fixe (+0.5%→+0.3%, +1.0%→+0.6%), identice
                        # pentru toate tranzactiile indiferent cat de mare era stop-loss-ul
                        # lor. Analiza a 91 tranzactii a aratat asimetrie 2.4x intre castig
                        # mediu si pierdere medie, exact din cauza asta: la un stop de 2.7%,
                        # riscai 2.7% ca sa protejezi doar 0.3% (raport ~9:1); la un stop de
                        # 1.2%, raportul era ~4:1. Acum raportul risc:protectie ramane
                        # constant, indiferent de volatilitatea monedei in acel moment.
                        for trig_ratio, floor_ratio in PROTECTED_STOP_RATIOS:
                            trig = stop_pct * trig_ratio
                            # v29.7: podeaua nu coboara sub PROTECTED_STOP_MIN_FLOOR, dar nici
                            # nu urca peste prag (altfel ne-ar scoate instant la armare).
                            floor = min(max(stop_pct * floor_ratio, PROTECTED_STOP_MIN_FLOOR), trig * 0.75)
                            if pnl_pct >= trig and (pos.get("protected_floor") is None or floor > pos["protected_floor"]):
                                pos["protected_floor"] = floor
                                pos["breakeven_activated"] = True
                                logger.info(f"🔒 {symbol}: Plasa urcata la +{floor*100:.2f}% (PnL curent +{pnl_pct*100:.1f}%, stop={stop_pct*100:.1f}%)")
                                send_telegram(f"🔒 {symbol}: Stop protejat la +{floor*100:.2f}% (PnL curent +{pnl_pct*100:.1f}%)")

                        if not pos.get("partial_sold") and pnl_pct >= PARTIAL_PROFIT_TRIGGER:
                            half_qty = floor_qty(symbol, pos["quantity"] / 2)
                            if half_qty > 0:
                                # v29.6: anulam stop-loss-ul vechi inainte de vanzarea partiala —
                                # el acopera cantitatea INTREAGA, care dupa vanzare nu mai exista.
                                cancel_exchange_stop_loss(symbol, pos.get("exchange_sl_id"))
                                pos["exchange_sl_id"] = None
                                r = place_order(symbol, "sell", quantity=half_qty)
                                if r.get("code") == "00000":
                                    pos["quantity"] -= half_qty
                                    pos["partial_sold"] = True
                                    pos["breakeven_activated"] = True
                                    if DRY_RUN: virtual_balance += half_qty * price * 0.999
                                    # v29.6: replasam stop-loss pentru cantitatea ramasa
                                    new_sl_price = entry * (1 - pos.get("stop_pct", 0.025))
                                    pos["exchange_sl_id"] = place_exchange_stop_loss(symbol, pos["quantity"], new_sl_price)
                                    send_telegram(f"💸 {symbol}: Vândut 50% la +{pnl_pct*100:.1f}%")
                                    save_state()
                                elif not DRY_RUN:
                                    logger.error(f"❌ Eroare partial SELL {symbol}: {r}")
                                    reconcile_position_balance(symbol, coin, pos)

                        should_sell, reason = False, ""
                        protected_floor = pos.get("protected_floor")

                        if pnl_pct <= -stop_pct:
                            should_sell, reason = True, f"🛑 SL {pnl_pct*100:.1f}% (Stop: {stop_pct*100:.1f}%)"
                        elif protected_floor is not None and pnl_pct <= protected_floor:
                            should_sell, reason = True, f"🔒 Stop protejat la +{protected_floor*100:.2f}% (PnL: {pnl_pct*100:+.1f}%)"
                        elif peak_pnl >= TRAILING_TRIGGER and drop_from_peak >= trailing_distance:
                            should_sell, reason = True, f"📉 Trailing (Vârf: +{peak_pnl*100:.1f}%, Acum: +{pnl_pct*100:.1f}%, dist:{trailing_distance*100:.1f}%)"
                        elif (peak_pnl < TRAILING_TRIGGER and rsi_15m > RSI_SELL
                              and drop_from_peak >= RSI_SELL_MIN_DROP_FROM_PEAK
                              and (not RSI_SELL_REQUIRES_PROFIT
                                   or net_pnl_pct(pnl_pct) >= RSI_SELL_MIN_NET_PROFIT)):
                            should_sell, reason = True, f"📊 RSI={rsi_15m} > {RSI_SELL} (net +{net_pnl_pct(pnl_pct)*100:.1f}%)"
                        else:
                            if (peak_pnl < TRAILING_TRIGGER and rsi_15m > RSI_SELL
                                    and drop_from_peak >= RSI_SELL_MIN_DROP_FROM_PEAK):
                                logger.info(f"🛡️ {symbol}: RSI={rsi_15m} ar fi vandut, dar PnL net "
                                            f"{net_pnl_pct(pnl_pct)*100:+.2f}% < {RSI_SELL_MIN_NET_PROFIT*100:.1f}% "
                                            f"— tin pozitia, las stop-loss-ul sa decida.")
                            opened_dt = datetime.fromisoformat(pos["opened_at"])
                            hours_held = (datetime.now() - opened_dt).total_seconds() / 3600
                            if hours_held >= MAX_HOLD_HOURS:
                                should_sell, reason = True, f"⏰ Time exit ({hours_held:.1f}h)"

                        if should_sell:
                            # v29.6: anulam intai stop-loss-ul de la exchange, ca sa nu ramana
                            # un ordin orfan dupa ce vindem noi (prin trailing, plasa de
                            # siguranta, RSI sau time exit) — altfel ar putea incerca mai
                            # tarziu sa vanda monede pe care nu le mai avem.
                            cancel_exchange_stop_loss(symbol, pos.get("exchange_sl_id"))
                            # v29.5 FIX RESTURI: la inchidere completa, vindem balanta REALA
                            # din cont, nu doar cantitatea urmarita intern (pos["quantity"]).
                            # Inainte, rotunjirea in jos (floor_qty) la fiecare tranzactie lasa
                            # mici resturi nevandute care nu erau niciodata "vazute" data
                            # viitoare — s-au acumulat in timp la ~$7 in BTC si ~$1.22 in ETH.
                            # Acum interogam balanta reala chiar inainte de vanzare si vindem
                            # tot ce gasim acolo (in limita preciziei permise de exchange).
                            if DRY_RUN:
                                sell_qty = floor_qty(symbol, pos["quantity"])
                            else:
                                real_bal = get_spot_balance(coin)
                                sell_qty = floor_qty(symbol, real_bal) if real_bal > 0 else floor_qty(symbol, pos["quantity"])
                            if sell_qty > 0:
                                result = place_order(symbol, "sell", quantity=sell_qty)
                                if result.get("code") == "00000":
                                    if DRY_RUN: virtual_balance += sell_qty * price * 0.999
                                    emoji = "✅" if pnl_pct > 0 else "❌"
                                    opened_dt = datetime.fromisoformat(pos["opened_at"])
                                    hours_held = (datetime.now() - opened_dt).total_seconds() / 3600

                                    net_pct = net_pnl_pct(pnl_pct)
                                    net_usd = (price - entry) * sell_qty - (entry * sell_qty + price * sell_qty) * FEE_RATE_PER_SIDE

                                    daily_realized_pnl += net_usd

                                    msg = (f"🔴 SELL {symbol}\n{reason}\n{emoji} PnL brut: {pnl_pct*100:+.1f}% | "
                                           f"net (cu taxe): {net_pct*100:+.1f}% (${net_usd:+.2f})\n"
                                           f"📅 PnL azi: {daily_realized_pnl:+.2f} USDT\n"
                                           f"{'🧪 SIM' if DRY_RUN else '💰 REAL'}")
                                    logger.info(msg); send_telegram(msg)
                                    log_trade_closed(symbol, entry, price, sell_qty, hours_held, reason, pos.get("regime", "?"),
                                                      entry_strategy=pos.get("entry_strategy", "?"),
                                                      rsi_at_entry=pos.get("rsi_at_entry"),
                                                      adx_at_entry=pos.get("adx_at_entry"),
                                                      volume_ratio_at_entry=pos.get("volume_ratio_at_entry"))

                                    trend_still_healthy = (REENTRY_ENABLED and "Trailing" in reason
                                                            and macro_uptrend and ema_ok
                                                            and adx and adx > REENTRY_ADX_MIN)
                                    if trend_still_healthy:
                                        reentry_armed[symbol] = time.time() + REENTRY_WINDOW_MINUTES * 60
                                        logger.info(f"🔄 {symbol}: iesire prin trailing, dar trend inca sanatos (ADX={adx}) — re-intrare armata {REENTRY_WINDOW_MINUTES}min, sar cooldown-ul.")
                                    else:
                                        last_sell_time[symbol] = time.time()
                                    del positions[symbol]
                                    save_state()
                                else:
                                    error_msg = result.get('msg', 'necunoscut')
                                    logger.error(f"❌ Eroare SELL: {result}")
                                    if not DRY_RUN and ("insufficient" in error_msg.lower() or "balance" in error_msg.lower()):
                                        corrected = reconcile_position_balance(symbol, coin, pos)
                                        if corrected is None:
                                            last_sell_time[symbol] = time.time()
                                            del positions[symbol]
                                            save_state()
                                    else:
                                        send_telegram(f"❌ Eroare SELL {symbol}: {error_msg}")
                            else:
                                last_sell_time[symbol] = time.time()
                                del positions[symbol]
                                save_state()
                except Exception as e:
                    logger.error(f"❌ Eroare {symbol}: {e}")

            check_and_manage_futures_shorts(total_equity, btc_healthy)

            save_state()
            update_heartbeat("ok", {"loop": "end"})
            logger.info(f"⏳ Aștept {LOOP_INTERVAL} secunde...\n")
            time.sleep(LOOP_INTERVAL)

        except Exception as e:
            logger.error(f"❌ Eroare bucla principală: {e}")
            update_heartbeat("error", {"error": str(e)})
            send_telegram(f"⚠️ Bot eroare: {e}")
            time.sleep(60)


def get_total_equity_bypass_dryrun():
    path = "/api/v2/spot/account/assets"
    full_path = path + "?coin=USDT"
    headers = get_headers("GET", full_path)
    data = safe_request("GET", BASE_URL + full_path, headers=headers)
    if data and data.get("code") == "00000":
        for asset in data.get("data", []):
            if asset["coin"] == "USDT": return float(asset["available"])
    return 0.0


if __name__ == "__main__":
    signal.signal(signal.SIGINT, handle_shutdown)
    signal.signal(signal.SIGTERM, handle_shutdown)
    start_health_server()
    run_bot()
