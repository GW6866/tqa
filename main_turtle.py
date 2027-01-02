# -*- coding: utf-8 -*-
r"""
海龟 10/55 日突破扫描器 · 新浪数据源版（免费、零依赖、无需 token）
==================================================================
数据来源：新浪财经公开行情接口
  · 列表：Market_Center.getHQNodeData  （含换手率/市值/成交额/北交所）
  · 日K：CN_MarketData.getKLineData    （最近 130 个交易日）

运行：D:\python.exe D:\main\main_turtle.py
试跑：D:\python.exe D:\main\main_turtle.py --test   只扫前 30 只
半量：D:\python.exe D:\main\main_turtle.py --half   只扫一半

加仓规则（原版海龟）：
  1. 每个 Unit 承担同样的 1% 资金风险
  2. 入场价 = 当日收盘
  3. 每上涨 0.5×ATR 加一个 Unit，最多 4 个 Unit
  4. 首仓止损 = 入场价 − 2×ATR；加满止损 = 加满均价 − 2×ATR
"""

import os
import sys
import json
import gzip
import ast
import csv
import re
import time
import urllib.request
import urllib.parse
import shutil
from datetime import datetime
from concurrent.futures import ThreadPoolExecutor, as_completed

# ===================== 参数区 =====================
CAPITAL = 100000         # 总资金（10 万元）
RISK_RATIO = 0.01        # 每 Unit 风险比例（1% = 1000 元）

SYS1_HIGH = 20           # 系统1：20日突破（经典海龟）
SYS2_HIGH = 55           # 系统2：55日突破
ATR_PERIOD = 20
EXIT_LOOKBACK = 20

MIN_AMT_YI = 0.05        # 成交额下限（亿元）= 500万
MIN_TURNOVER_5AVG = 0.5  # 5日均换手下限（%）
MAX_TURNOVER_STD = 5     # 5日换手标准差上限

KLINE_LEN = 130          # 拉多少根日K
WORKERS = int(os.environ.get("TURTLE_WORKERS") or 4)   # 并发线程数（云端可用 TURTLE_WORKERS=16 提速）
OUT_NAME = "海龟10-55突破看板.html"
WEB = os.environ.get("TURTLE_WEB") == "1"   # 云端发布模式：历史链接走相对路径
# 增量模式：历史日K 读本地缓存，当天只用列表接口补一根 → 全市场只需约 56 个请求
HIST_MODE = os.environ.get("TURTLE_HIST") == "1"
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
BARS_CACHE = os.path.join(BASE_DIR, "bars_cache.json.gz")
# ==================================================

UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36")
ALLOW_BOARD = {"北交所", "科创板", "创业板", "深证主板", "上证主板"}


def http_get(url, timeout=25):
    req = urllib.request.Request(url, headers={
        "User-Agent": UA,
        "Referer": "https://finance.sina.com.cn/",
    })
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read().decode("utf-8", errors="ignore")


def http_get_bytes(url, timeout=25):
    """返回原始字节（F10 页面是 GB18030 编码，不能用 utf-8 解码）"""
    req = urllib.request.Request(url, headers={
        "User-Agent": UA,
        "Referer": "https://finance.sina.com.cn/",
    })
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


def lax_json(txt):
    """新浪返回的 JSON key 无引号，补上后再解析"""
    txt = txt.strip()
    if not txt or txt == "null":
        return None
    txt = re.sub(r"(\{|,)\s*([A-Za-z_][A-Za-z0-9_]*)\s*:", r'\1"\2":', txt)
    return json.loads(txt)


def safe_float(v, default=0.0):
    try:
        if v is None or v == "" or v == "-":
            return default
        return float(v)
    except Exception:
        return default


# ===== 拼音首字母：给「快速查找」支持名称首字母（ZTDZ → 证通电子）=====
_PYLIB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "pylibs")
if os.path.isdir(_PYLIB) and _PYLIB not in sys.path:
    sys.path.insert(0, _PYLIB)
try:
    from pypinyin import lazy_pinyin as _lazy_pinyin, Style as _PyStyle
    _PY_OK = True
except Exception:
    _PY_OK = False

# 没有 pypinyin 时的兜底：GB2312 首字母区间表（只求能搜到，不追求多音字精确）
_GB_EDGE = [
    (0xB0A1, "a"), (0xB0C5, "b"), (0xB2C1, "c"), (0xB4EE, "d"), (0xB6EA, "e"),
    (0xB7A2, "f"), (0xB8C1, "g"), (0xB9FE, "h"), (0xBBF7, "j"), (0xBFA6, "k"),
    (0xC0AC, "l"), (0xC2E8, "m"), (0xC4C3, "n"), (0xC5B6, "o"), (0xC5BE, "p"),
    (0xC6DA, "q"), (0xC8BB, "r"), (0xC8F6, "s"), (0xCBFA, "t"), (0xCDDA, "w"),
    (0xCEF4, "x"), (0xD1B9, "y"), (0xD4D1, "z"), (0xD7FA, "z"),
]


def _gb_initial(ch):
    try:
        b = ch.encode("gb2312")
    except Exception:
        return ""
    if len(b) != 2:
        return ""
    n = (b[0] << 8) + b[1]
    letter = ""
    for edge, lb in _GB_EDGE:
        if n >= edge:
            letter = lb
        else:
            break
    return letter


_PY_CACHE = {}


def py_initials(name):
    """名称 → 拼音首字母（小写，非汉字原样保留，如 *ST 海龙 → *sthl）"""
    name = str(name or "").strip()
    if not name:
        return ""
    hit = _PY_CACHE.get(name)
    if hit is not None:
        return hit
    if _PY_OK:
        try:
            s = "".join(_lazy_pinyin(name, style=_PyStyle.FIRST_LETTER))
        except Exception:
            s = "".join(_gb_initial(c) if "\u4e00" <= c <= "\u9fa5" else c for c in name)
    else:
        s = "".join(_gb_initial(c) if "\u4e00" <= c <= "\u9fa5" else c for c in name)
    s = s.lower()
    _PY_CACHE[name] = s
    return s


def get_exchange(code):
    """交易所归属"""
    code = str(code)
    if code.startswith("60") or code.startswith("68") or code.startswith("69"):
        return "上交所"
    if code.startswith("00") or code.startswith("30"):
        return "深交所"
    return "北交所"


def get_board(code):
    code = str(code)
    if code.startswith("688") or code.startswith("689"):
        return "科创板"
    if code.startswith("300") or code.startswith("301"):
        return "创业板"
    if code.startswith("00"):
        return "深证主板"
    if code.startswith("60"):
        return "上证主板"
    if code.startswith("92") or code.startswith("8"):
        return "北交所"
    return "其他"


def fetch_stock_list():
    """新浪全市场列表"""
    rows = []
    page = 1
    num = 100
    tpl = ("http://vip.stock.finance.sina.com.cn/quotes_service/api/json_v2.php/"
           "Market_Center.getHQNodeData?page=%d&num=%d&sort=symbol&asc=1"
           "&node=hs_a&symbol=&_s_r_a=page")
    while page <= 80:
        arr = None
        for attempt in range(3):
            try:
                arr = lax_json(http_get(tpl % (page, num), timeout=30))
                break
            except Exception as e:
                if attempt == 2:
                    print("  列表第 %d 页失败：%s" % (page, e))
                time.sleep(1.0 + attempt)
        if not arr or not isinstance(arr, list):
            break
        rows.extend(arr)
        if len(arr) < num:
            break
        page += 1
        time.sleep(0.25)
    return rows


def load_bars_cache():
    """读取本地历史日K缓存 {symbol: [[day,o,h,l,c,v], ...]}"""
    try:
        with gzip.open(BARS_CACHE, "rb") as f:
            return json.loads(f.read().decode("utf-8"))
    except Exception:
        return {}


def save_bars_cache(cache):
    try:
        tmp = BARS_CACHE + ".tmp"
        with gzip.open(tmp, "wb", compresslevel=6) as f:
            f.write(json.dumps(cache, separators=(",", ":")).encode("utf-8"))
        os.replace(tmp, BARS_CACHE)
    except Exception as e:
        print("   [warn] 历史缓存写入失败：%s" % e)


def market_quote_date():
    """用上证指数的行情时间戳判断"今天开盘了没有"，避免节假日/周末补出假K线"""
    try:
        txt = http_get("https://hq.sinajs.cn/list=sh000001", timeout=15)
        parts = txt.split('"')[1].split(",")
        if len(parts) > 31 and parts[30] and float(parts[9] or 0) > 0:
            return parts[30]
    except Exception:
        pass
    return ""


def bars_to_arr(bars, datalen=KLINE_LEN):
    return [{"day": b[0], "open": b[1], "high": b[2], "low": b[3],
             "close": b[4], "volume": b[5]} for b in bars[-datalen:]]


def fetch_kline(symbol, datalen=KLINE_LEN):
    """新浪日K，带重试"""
    url = ("https://money.finance.sina.com.cn/quotes_service/api/json_v2.php/"
           "CN_MarketData.getKLineData?symbol=%s&scale=240&ma=no&datalen=%d"
           % (symbol, datalen))
    last = None
    for attempt in range(3):
        try:
            return lax_json(http_get(url, timeout=30)) or []
        except Exception as e:
            last = e
            time.sleep(1.0 + attempt * 1.5)
    raise last


def parse_bars(arr, float_shares):
    """(date, open, close, high, low, amount_yuan, pct, turnover%)"""
    out = []
    prev_close = None
    for b in arr:
        try:
            o = float(b["open"]); h = float(b["high"])
            l = float(b["low"]); c = float(b["close"])
            v = float(b["volume"])
        except Exception:
            continue
        pct = ((c / prev_close - 1) * 100) if prev_close else 0.0
        tor = (v / float_shares * 100) if float_shares > 0 else 0.0
        out.append((str(b["day"]), o, c, h, l, v * c, pct, tor))
        prev_close = c
    return out


def mean(xs):
    return sum(xs) / len(xs) if xs else 0.0


# ===== 异动采集：量价异动 / 贴近突破 / 破位预警（全市场，不限命中股）=====
MOVE_ROWS = []


def collect_move(it, arr, float_shares):
    """从日K里算出当天是否"不对劲"，返回一行异动记录"""
    try:
        bars = parse_bars(arr, float_shares)
        if len(bars) < 26:
            return None
        day, o, c, h, l, amt, pct, tor = bars[-1]
        prev_c = bars[-2][2]
        if prev_c <= 0 or c <= 0:
            return None
        p5 = bars[-6:-1]
        amt5 = mean([b[5] for b in p5])
        tor5 = mean([b[7] for b in p5])
        amt_ratio = (amt / amt5) if amt5 > 0 else 0.0
        tor_ratio = (tor / tor5) if tor5 > 0 else 0.0
        amp = (h - l) / prev_c * 100.0
        gap = (o / prev_c - 1) * 100.0
        hi20 = max(b[3] for b in bars[-21:-1])
        hi55 = max(b[3] for b in bars[-56:-1]) if len(bars) >= 56 else hi20
        lo20 = min(b[4] for b in bars[-21:-1])
        d20 = (hi20 / c - 1) * 100.0
        d55 = (hi55 / c - 1) * 100.0
        seg = bars[-ATR_PERIOD:]
        trs = []
        for i in range(1, len(seg)):
            pc = seg[i - 1][2]
            trs.append(max(seg[i][3] - seg[i][4], abs(seg[i][3] - pc), abs(seg[i][4] - pc)))
        atr = mean(trs)
        return {
            "code": it["code"], "name": it["name"], "board": it["board"],
            "close": c, "pct": pct, "amt_yi": amt / 1e8, "mv": it["mv"],
            "amt_ratio": amt_ratio, "tor": tor, "tor_ratio": tor_ratio,
            "amp": amp, "gap": gap, "hi20": hi20, "hi55": hi55,
            "d20": d20, "d55": d55, "lo20": lo20, "atr": atr,
            "brk": (c / lo20 - 1) * 100.0 if lo20 > 0 else 0.0,
        }
    except Exception:
        return None


def std(xs):
    if len(xs) < 2:
        return 0.0
    m = mean(xs)
    return (sum((x - m) ** 2 for x in xs) / (len(xs) - 1)) ** 0.5


# ===================== 口诀标签体系（与前端 TAG_CFG 一致） =====================
TAG_CFG = {
    "坑底横盘":     {"type": "good", "text": "✔坑底横盘"},
    "连续小涨":     {"type": "good", "text": "✔连续小涨"},
    "急跌无量洗盘": {"type": "good", "text": "✔急跌无量洗盘"},
    "趋势向上":     {"type": "good", "text": "✔趋势向上"},
    "低热度":       {"type": "good", "text": "✔低热度"},
    "回调阴线":     {"type": "good", "text": "✔回调阴线"},
    "突破10日新高": {"type": "good", "text": "✔突破10日新高"},
    "突破55日新高": {"type": "good", "text": "✔突破55日新高"},

    "⚠连续大涨":   {"type": "bad", "text": "⚠连续大涨"},
    "⚠放量急跌":   {"type": "bad", "text": "⚠放量急跌"},
    "⚠阴跌走弱":   {"type": "bad", "text": "⚠阴跌走弱"},
    "⚠短线急冲":   {"type": "bad", "text": "⚠短线急冲"},

    "无匹配":       {"type": "none", "text": "无匹配"},
}


def _ma(xs, n):
    return mean(xs[-n:]) if len(xs) >= n else mean(xs)


def make_tags(bars, close, high_today, h10, h55, tor):
    """按口诀体系自动打标签，返回 [{"t":文字, "k":good/bad/none}]"""
    closes = [b[2] for b in bars]
    highs = [b[3] for b in bars]
    lows = [b[4] for b in bars]
    amts = [b[5] for b in bars]
    pcts = [b[6] for b in bars]
    tags = []

    def add(key):
        cfg = TAG_CFG.get(key)
        if cfg:
            tags.append({"t": cfg["text"], "k": cfg["type"]})

    # —— 突破标签
    if high_today > h55:
        add("突破55日新高")
    else:
        add("突破10日新高")

    if len(closes) < 65:
        return tags + [{"t": "无匹配", "k": "none"}]

    ma20 = _ma(closes, 20)
    ma60 = _ma(closes, 60)
    ma20_prev = mean(closes[-40:-20])
    amt20 = mean(amts[-20:])
    amt3 = mean(amts[-3:])
    amt5 = mean(amts[-5:])
    p3 = pcts[-3:]
    p5 = pcts[-5:]
    rng20 = (max(highs[-20:]) - min(lows[-20:])) / close if close > 0 else 9.0

    # —— 利好形态
    if rng20 < 0.10 and close < max(highs) * 0.90:
        add("坑底横盘")
    if all(p > 0 for p in p3) and sum(p3) < 8 and max(p3) < 3.5:
        add("连续小涨")
    if sum(p3) < -4 and amt20 > 0 and amt3 < amt20 * 0.75:
        add("急跌无量洗盘")
    if close > ma20 > ma60 and ma20 > ma20_prev:
        add("趋势向上")
    if 0 < tor < 1.0:
        add("低热度")
    if -5 < pcts[-1] < 0 and amt20 > 0 and amt5 < amt20 * 0.85:
        add("回调阴线")

    # —— 风险形态
    if all(p > 0 for p in p3) and sum(p3) > 12:
        add("⚠连续大涨")
    if pcts[-1] < -5 and amt20 > 0 and amts[-1] > amt20 * 1.5:
        add("⚠放量急跌")
    if sum(p5) < -5 and sum(1 for p in p5 if p < 0) >= 4:
        add("⚠阴跌走弱")
    if sum(p5) > 20:
        add("⚠短线急冲")

    if len(tags) == 1:
        add("无匹配")
    return tags


def to_symbol(code):
    c = str(code)
    if c.startswith("6"):
        return "sh" + c
    if c.startswith("0") or c.startswith("3"):
        return "sz" + c
    return "bj" + c


def enrich_kline(results, datalen=400):
    """为命中的股票补拉长周期 K 线（画 5/10/20/55/360 日均线用）"""
    if not results:
        return

    def worker(r):
        try:
            arr = fetch_kline(to_symbol(r["ts_code"]), datalen)
            r["dates"] = [str(b["day"]) for b in arr]
            r["closes"] = [round(float(b["close"]), 2) for b in arr]
            r["opens"] = [round(float(b["open"]), 2) for b in arr]
            r["highs"] = [round(float(b["high"]), 2) for b in arr]
            r["lows"] = [round(float(b["low"]), 2) for b in arr]
            r["vols"] = [round(float(b.get("volume") or 0) / 1000000.0, 2) for b in arr]
        except Exception:
            r["dates"] = []
            r["closes"] = []
            r["opens"] = []
            r["highs"] = []
            r["lows"] = []
            r["vols"] = []
        return r

    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        list(ex.map(worker, results))
    ok = sum(1 for r in results if r.get("closes"))
    print("      长周期K线补拉完成：%d/%d 只" % (ok, len(results)))


# ===== 基本面（新浪 F10 页面，单位：万元）=====
FUND_CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fund_cache.json")
FUND_TTL = 7 * 86400
URL_CORP = "https://vip.stock.finance.sina.com.cn/corp/go.php/vCI_CorpInfo/stockid/%s.phtml"
URL_HOLD = "https://vip.stock.finance.sina.com.cn/corp/go.php/vCI_StockHolder/stockid/%s.phtml"
URL_BAL = "https://money.finance.sina.com.cn/corp/go.php/vFD_BalanceSheet/stockid/%s/ctrl/%d/displaytype/4.phtml"
URL_PRF = "https://money.finance.sina.com.cn/corp/go.php/vFD_ProfitStatement/stockid/%s/ctrl/%d/displaytype/4.phtml"


def _car(x):
    s = re.sub(r"<[^>]+>", "", x)
    s = s.replace("&nbsp;", " ").replace("&amp;", "&")
    s = s.replace("&lt;", "<").replace("&gt;", ">").replace("&quot;", '"')
    return re.sub(r"\s+", " ", s).strip()


def _corp_fields(txt):
    def f(label):
        m = re.search(r'<td[^>]*>' + label + r'[：:]</td>\s*<td[^>]*>(.*?)</td>', txt, re.S)
        return _car(m.group(1)) if m else ""
    return {"cname": f("公司名称"), "list_date": f("上市日期"),
            "main": f("主营业务"), "intro": f("公司简介"), "addr": f("办公地址")}


def _holders(txt):
    pos = txt.find("股东名称")
    if pos < 0:
        return []
    out = []
    for row in re.findall(r"<tr[^>]*>(.*?)</tr>", txt[pos:pos + 120000], re.S)[:14]:
        tds = [_car(x) for x in re.findall(r"<td[^>]*>(.*?)</td>", row, re.S)]
        if len(tds) >= 5 and tds[0].isdigit():
            out.append({"name": tds[1], "shares": tds[2], "pct": tds[3], "kind": tds[4]})
        if len(out) >= 10:
            break
    return out


def _fin_item(txt, items):
    """在报表里按候选科目名取第一项数值（万元）与报告期"""
    rp = ""
    dm = re.search(r"报表日期.*?(\d{4}-\d{2}-\d{2})", txt, re.S)
    if dm:
        rp = dm.group(1)
    for item in items:
        i = txt.find(item)
        if i < 0:
            continue
        m = re.search(r"</td>\s*<td[^>]*>(.*?)</td>", txt[i:i + 400], re.S)
        if not m:
            continue
        v = _car(m.group(1)).replace(",", "")
        if not v or v in ("--", "-"):
            continue
        try:
            return float(v), rp
        except ValueError:
            continue
    return None, rp


def fetch_fund(code):
    d = {"cname": "", "list_date": "", "main": "", "intro": "", "addr": "",
         "holders": [], "money": None, "revenue": None, "report": ""}
    try:
        d.update(_corp_fields(http_get_bytes(URL_CORP % code).decode("gb18030", "ignore")))
    except Exception:
        pass
    try:
        d["holders"] = _holders(http_get_bytes(URL_HOLD % code).decode("gb18030", "ignore"))
    except Exception:
        pass
    y0 = datetime.now().year
    for y in (y0, y0 - 1, y0 - 2):
        try:
            txt = http_get_bytes(URL_BAL % (code, y)).decode("gb18030", "ignore")
        except Exception:
            continue
        v, rp = _fin_item(txt, ["货币资金", "现金及现金等价物"])
        if v is not None:
            d["money"] = v
            d["report"] = d["report"] or rp
            break
    for y in (y0, y0 - 1, y0 - 2):
        try:
            txt = http_get_bytes(URL_PRF % (code, y)).decode("gb18030", "ignore")
        except Exception:
            continue
        v, rp = _fin_item(txt, ["营业总收入", "营业收入"])
        if v is not None:
            d["revenue"] = v
            d["report"] = d["report"] or rp
            break
    return d


def enrich_fund(results):
    """为命中股票补基本面（公司简介 / 十大股东 / 货币资金 / 主营收入），本地缓存 7 天"""
    if not results:
        return
    cache = {}
    if os.path.exists(FUND_CACHE):
        try:
            with open(FUND_CACHE, "r", encoding="utf-8") as f:
                cache = json.load(f)
        except Exception:
            cache = {}
    now = time.time()
    need = []
    for r in results:
        c = cache.get(r["ts_code"])
        if c and now - c.get("ts", 0) < FUND_TTL:
            d = c.get("d", {})
            # 抓空的记录只缓存 30 分钟，避免一次失败锁死 7 天
            if d.get("holders") or d.get("money") is not None or now - c.get("ts", 0) < 1800:
                r["fund"] = d
                continue
        need.append(r["ts_code"])

    def worker(code):
        last = {}
        for attempt in range(2):
            try:
                time.sleep(0.3 if attempt == 0 else 1.5)
                d = fetch_fund(code)
                last = d
                if d.get("holders") or d.get("money") is not None:
                    return code, d
            except Exception:
                pass
        return code, last

    if need:
        print("      补拉基本面（简介/股东/财务 %d 只，其余走缓存）……" % len(need))
        with ThreadPoolExecutor(max_workers=2) as ex:
            for code, d in ex.map(worker, need):
                cache[code] = {"ts": now, "d": d}
    for r in results:
        if "fund" not in r:
            r["fund"] = (cache.get(r["ts_code"]) or {}).get("d", {})
    try:
        with open(FUND_CACHE, "w", encoding="utf-8") as f:
            json.dump(cache, f, ensure_ascii=False)
    except Exception:
        pass
    okh = sum(1 for r in results if r.get("fund", {}).get("holders"))
    okm = sum(1 for r in results if r.get("fund", {}).get("money") is not None)
    print("      基本面补拉完成：股东 %d/%d，财务 %d/%d" % (okh, len(results), okm, len(results)))


def analyze(code, name, mv_yi, arr, float_shares, float_mv=0.0):
    bars = parse_bars(arr, float_shares)
    n = len(bars)
    need = SYS2_HIGH + ATR_PERIOD + 5
    if n < need:
        return None

    highs = [b[3] for b in bars]
    lows = [b[4] for b in bars]
    closes = [b[2] for b in bars]
    amts = [b[5] for b in bars]
    pcts = [b[6] for b in bars]
    tors = [b[7] for b in bars]

    trs = []
    for i in range(n - ATR_PERIOD, n):
        tr = max(highs[i] - lows[i],
                 abs(highs[i] - closes[i - 1]),
                 abs(lows[i] - closes[i - 1]))
        trs.append(tr)
    atr = mean(trs)

    close = closes[-1]
    high_today = highs[-1]
    if atr <= 0 or close <= 0:
        return None

    h10 = max(highs[-SYS1_HIGH - 1:-1])
    h55 = max(highs[-SYS2_HIGH - 1:-1])
    l10 = min(lows[-11:-1])
    l20 = min(lows[-EXIT_LOOKBACK - 1:-1])

    amount_yi = amts[-1] / 100000000.0
    tor = tors[-1]
    tor5 = tors[-5:]
    tor5_mean = mean(tor5)
    tor5_std = std(tor5)
    pct = pcts[-1]

    if amount_yi < MIN_AMT_YI:
        return None
    if tor5_mean > 0:
        if tor5_mean < MIN_TURNOVER_5AVG or tor5_std > MAX_TURNOVER_STD:
            return None

    if high_today > h55:
        signal = 2
        signal_text = "系统2突破(55日)"
    elif high_today > h10:
        signal = 1
        signal_text = "系统1突破(20日)"
    else:
        return None

    tags = make_tags(bars, close, high_today, h10, h55, tor)

    # 原版四个 Unit 等风险
    unit_risk = CAPITAL * RISK_RATIO
    shares = int(unit_risk / (2 * atr))
    if shares <= 0:
        shares = 1

    # 首仓价 = 被突破的前高（原版海龟在突破价位成交；当日若跳空高开，按开盘价成交）
    break_px = h55 if signal == 2 else h10
    open_today = bars[-1][1]
    p0 = max(break_px, open_today) if open_today > 0 else break_px
    p1 = p0 + 0.5 * atr
    p2 = p0 + 1.0 * atr
    p3 = p0 + 1.5 * atr
    u0 = u1 = u2 = u3 = shares
    total_shares = u0 + u1 + u2 + u3
    avg_cost = (u0 * p0 + u1 * p1 + u2 * p2 + u3 * p3) / total_shares
    full_stop = p3 - 2 * atr   # 原版海龟：最后一档入场价 − 2N（加满后整仓止损）
    first_stop = p0 - 2 * atr
    cost_total = avg_cost * total_shares
    capital_pct = cost_total / CAPITAL * 100
    next_pct = 0.5 * atr / p0 * 100
    out_pct = (close / h55 - 1) * 100

    return {
        "ts_code": code,
        "name": name,
        "board": get_board(code),
        "exchange": get_exchange(code),
        "trade_date": bars[-1][0],
        "close": round(close, 2),
        "pct_chg": round(pct, 2),
        "high_today": round(high_today, 2),
        "h10": round(h10, 2),
        "h55": round(h55, 2),
        "out_pct": round(out_pct, 2),
        "atr": round(atr, 3),
        "amount_yi": round(amount_yi, 2),
        "turnover_rate": round(tor, 2),
        "turn5_mean": round(tor5_mean, 2),
        "total_mv": round(mv_yi, 2),
        "float_mv": round(float_mv, 2),
        "p0": round(p0, 2), "p1": round(p1, 2), "p2": round(p2, 2), "p3": round(p3, 2),
        "u0": u0, "u1": u1, "u2": u2, "u3": u3,
        "sum_share": total_shares,
        "avg_price": round(avg_cost, 2),
        "stop_price": round(first_stop, 2),
        "full_stop": round(full_stop, 2),
        "cost_total": round(cost_total, 0),
        "capital_pct": round(capital_pct, 1),
        "next_trigger_pct": round(next_pct, 2),
        "l10_exit": round(l10, 2),
        "l20_exit": round(l20, 2),
        "signal": signal,
        "signal_text": signal_text,
        "tags": tags,
        "advise": "海龟系统2突破，可按 Unit 分批建仓" if signal == 2 else "仅10日突破，波动偏大，谨慎追高",
        "score": round(tor5_mean, 2),
    }


# ===== 会员套餐（收费模式：注册即付费开通）=====
PLANS = [
    {"key": "basic", "name": "基础", "price": 99.9, "priceTxt": "99.9", "days": 30, "lv": 1, "term": "1 个月",
     "desc": ["今日突破信号全量", "卡片筛选 / 快速查找", "不含历史回看与综合研判"]},
    {"key": "std", "name": "标准", "price": 999, "priceTxt": "999", "days": 180, "lv": 2, "term": "6 个月",
     "desc": ["基础全部", "历史回看 12 个交易日", "表格与仓位监控"]},
    {"key": "pro", "name": "高级", "price": 9999, "priceTxt": "9,999", "days": 365, "lv": 3, "term": "1 年",
     "desc": ["标准全部", "重复出现提示面板", "综合研判智能体"]},
    {"key": "super", "name": "超级", "price": 99999, "priceTxt": "99,999", "days": 0, "lv": 4, "term": "永久",
     "desc": ["高级全部", "注册人员名单 / 多人管理", "永久有效，含后续升级"]},
]


def plan_cards_html():
    """登录页里的四张套餐卡（价格与权益只在 PLANS 里改一处）"""
    out = ['<div class="plan-grid">']
    for p in PLANS:
        out.append(
            '<button type="button" class="plan-card" data-plan="' + p["key"] + '" onclick="pickPlan(this)">'
            '<span class="pl-tag">' + p["term"] + '</span>'
            '<span class="pl-name">' + p["name"] + '</span>'
            '<span class="pl-price"><i>¥</i>' + p["priceTxt"] + '</span>'
            '<span class="pl-desc">' + "<br>".join(p["desc"]) + '</span>'
            '</button>')
    out.append('</div>')
    return "".join(out)


def plans_json():
    return json.dumps({p["key"]: {"name": p["name"], "price": p["price"], "priceTxt": p["priceTxt"],
                                  "days": p["days"], "lv": p["lv"], "term": p["term"]}
                       for p in PLANS}, ensure_ascii=False)


HTML_TEMPLATE = """<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>猎手 TQA · 20/55 突破看板</title>
<style>
* {box-sizing:border-box;margin:0;padding:0;font-family:"Microsoft YaHei","PingFang SC",system-ui,sans-serif;}
body {background:#070c14;background-image:radial-gradient(1200px 600px at 12% -8%, #14304f55, transparent 62%),radial-gradient(900px 520px at 92% -4%, #2a1b3d44, transparent 58%);background-repeat:no-repeat;color:#e8f0fb;padding:26px 30px 70px;font-size:14px;}

.hero {display:flex;justify-content:space-between;align-items:flex-start;gap:24px;padding:22px 26px;margin-bottom:16px;background:linear-gradient(135deg,#122035,#0e1826 62%,#0b1420);border:1px solid #1f3550;border-radius:16px;box-shadow:0 10px 30px #00000066;}
.hero h1 {font-size:24px;color:#f2f7ff;letter-spacing:.5px;margin-bottom:9px;font-weight:700;}
.hero h1 em {font-style:normal;color:#6ec1ff;}
.hero h1 .h1tag {font-size:14px;color:#8fa6c4;font-weight:600;letter-spacing:1px;margin-left:8px;}
@media (max-width:760px){.hero h1 .h1tag{display:block;margin:6px 0 0;font-size:12px;letter-spacing:.5px;}}
.hero-sub {font-size:13px;color:#8fa6c4;line-height:2;}
.hero-sub b {color:#89f2c2;font-weight:600;}
.hero-time {font-size:12px;color:#7288a7;text-align:right;line-height:1.9;white-space:nowrap;padding-top:4px;}

.cards {display:grid;grid-template-columns:repeat(auto-fit,minmax(106px,1fr));gap:11px;margin-bottom:18px;}
.card {background:linear-gradient(160deg,#132033,#101a29);border:1px solid #1f3550;border-radius:12px;padding:15px 17px;transition:.18s;}
.card:hover {border-color:#2f5a86;transform:translateY(-2px);}
.card-num {font-size:27px;font-weight:700;color:#eaf3ff;line-height:1.2;letter-spacing:.5px;}
.card-num.g {color:#4ade80;}
.card-num.b {color:#6ec1ff;}
.card-num.r {color:#ff8a8a;}
.card-num.y {color:#ffd166;}
.card-num.p {color:#c77dff;}
.card-num.gold {color:#f5c451;}
.pick-block {border:1px solid #6b5320;background:linear-gradient(180deg,#1a1608,#0f1521 60%);border-radius:14px;padding:2px 14px 16px;margin:22px 0 10px;box-shadow:0 0 0 1px rgba(245,196,81,.06) inset;}
.pick-title {margin:16px 0 12px;background:linear-gradient(90deg,#3d3007,#1c1a0e 78%);border:1px solid #6b5320;border-left:3px solid #f5c451;color:#f8e1a4;}
.pick-title .cnt {color:#f5c451;background:#2a2408;border-color:#6b5320;}
.card-lbl {font-size:12px;color:#7d93b0;margin-top:4px;letter-spacing:.6px;}
.card[data-f] {cursor:pointer;}
.card-on {border-color:#3f8be0 !important;background:linear-gradient(160deg,#17324e,#122438) !important;box-shadow:0 0 0 1px #3f8be055, 0 8px 22px #00000055;}
.card-on .card-lbl {color:#a9c4e8;}
.filter-bar {display:flex;align-items:center;gap:14px;margin:-4px 0 16px;padding:10px 16px;background:#0f2338;border:1px solid #1e3f60;border-radius:10px;font-size:13px;color:#9fc6ea;}
.filter-bar b {color:#6ec1ff;font-weight:600;}
.filter-bar button {background:#1b3552;color:#cfe4ff;border:1px solid #2b5687;border-radius:8px;padding:5px 12px;cursor:pointer;font-size:12px;}
.filter-bar button:hover {background:#24456a;}
.tip-line {font-size:12px;color:#7d93b0;line-height:1.9;margin:-2px 0 12px;padding:0 2px;}

h2 {color:#dbe9fb;margin-bottom:10px;font-size:20px;}
h3 {margin:28px 0 12px;color:#c9dcf3;font-size:15.5px;font-weight:600;}

.warn-bar {background:#241d0d;color:#e8d5a2;padding:12px 16px;border-radius:10px;margin:0 0 14px;font-size:12.5px;line-height:1.85;border:1px solid #3a3116;border-left:3px solid #c9a227;}

.legend {background:#0e1826;border:1px solid #1d2f47;border-radius:10px;padding:12px 16px;margin:0 0 18px;font-size:12px;color:#8fa6c4;line-height:2.1;}
.legend b {color:#c9d8f0;}

.tag-good,.tag-bad,.tag-none {display:inline-block;padding:2px 9px;margin:2px 3px;border-radius:999px;font-size:11.5px;font-weight:500;border:1px solid transparent;white-space:nowrap;}
.tag-good {color:#5ee693;background:#0e2a1d;border-color:#1c4d33;}
.tag-bad {color:#ff8a8a;background:#301416;border-color:#5a2226;}
.tag-none {color:#9aa8b8;background:#161f2b;border-color:#26313f;}

.sec-title {display:flex;align-items:center;gap:12px;margin:26px 0 10px;padding:12px 16px;background:linear-gradient(90deg,#16283f,#101b2a 78%);border:1px solid #1f3550;border-left:3px solid #3f8be0;border-radius:10px;color:#dce9fa;font-size:14.5px;font-weight:600;}
.sec-title .cnt {color:#6ec1ff;font-weight:500;font-size:12px;background:#0e2137;border:1px solid #1e3f60;padding:2px 10px;border-radius:999px;}

table {border-collapse:separate;border-spacing:0;width:100%;margin:10px 0 20px;font-size:13px;background:#0d1725;border:1px solid #1d2f47;border-radius:10px;overflow:hidden;}
th,td {padding:9px 11px;white-space:nowrap;text-align:left;}
thead th {background:linear-gradient(180deg,#1b2e47,#152437);color:#a9c4e8;font-weight:600;font-size:12.5px;border-bottom:1px solid #24405f;}
tbody td {border-bottom:1px solid #16243a;}
tbody tr:last-child td {border-bottom:none;}
tbody tr:nth-child(even) {background:#0f1a2b;}
tbody tr:hover {background:#16283f;}
th.sorted {background:linear-gradient(180deg,#2b5079,#22405f);color:#ffffff;}
th[onclick] {cursor:pointer;}
th[onclick]:hover {color:#ffffff;background:#22405f;}
th.col-rn {width:44px;text-align:right;color:#5f7d9e;cursor:default;}
td.rn {text-align:right;color:#5f7d9e;font-variant-numeric:tabular-nums;font-size:12.5px;background:#0b1523;border-right:1px solid #16243a;}
.scheme-bar {display:flex;align-items:center;gap:8px;margin:0 0 12px;font-size:12px;color:#8fa6c4;flex-wrap:wrap;}
.scheme-bar .sb-lbl {color:#7d93b0;margin-right:2px;}
.scheme-btn {background:#132239;color:#9fb6d4;border:1px solid #24405f;border-radius:8px;padding:5px 13px;cursor:pointer;font-size:12.5px;transition:.15s;}
.scheme-btn:hover {background:#1b3552;color:#e6edf7;border-color:#31577f;}
.scheme-sel {background:#0f1c2c;color:#c3d6ee;border:1px solid #24405f;border-radius:8px;padding:5px 10px;font-size:12.5px;min-width:130px;}
.search-bar {display:flex;align-items:center;gap:8px;margin:0 0 10px;font-size:12px;color:#8fa6c4;flex-wrap:wrap;}
.search-bar .sb-lbl {color:#7d93b0;}
.kw-box {background:#0f1c2c;color:#e6edf7;border:1px solid #24405f;border-radius:8px;padding:6px 11px;font-size:13px;width:250px;outline:none;transition:.15s;}
.kw-box::placeholder {color:#54708f;}
.kw-box:focus {border-color:#3a6fa3;box-shadow:0 0 0 2px rgba(58,111,163,.18);}

.hist-wrap {margin:0 0 16px;border:1px solid #5a4a20;background:linear-gradient(180deg,#171407,#0f1521 62%);border-radius:12px;padding:2px 14px 12px;}
.hist-title {display:flex;align-items:center;gap:10px;margin:12px 0 8px;font-size:13px;color:#f0d995;flex-wrap:wrap;}
.hist-title b {color:#f5c451;font-size:13.5px;}
.hist-title .cnt {color:#f5c451;background:#2a2408;border:1px solid #6b5320;border-radius:999px;padding:1px 9px;font-size:11.5px;}
.hist-flag {display:inline-block;font-size:11px;padding:2px 8px;border-radius:999px;border:1px solid #1e5a3d;background:#0d2a1d;color:#4ade80;}
.hist-flag.off {border-color:#5a4a20;background:#241f0d;color:#d9c07a;}
.hist-note {font-size:11.5px;color:#8b7a4e;line-height:1.85;padding:4px 0 2px;}
.hist-wrap table {background:#0d1520;border:1px solid #3a3116;}
.hist-wrap thead th {background:linear-gradient(180deg,#2a2408,#1c1a0e);color:#f0d995;border-bottom:1px solid #3a3116;}
.hist-wrap tbody td {border-bottom:1px solid #241f10;}
.hist-wrap tbody tr:nth-child(even) {background:#131208;}
.hist-wrap tbody tr:hover {background:#1c1a0e;}
.hist-wrap td.rn {background:#0b0f08;border-right:1px solid #241f10;}
.reg-bar {display:flex;align-items:center;gap:8px;margin:0 0 12px;padding:10px 14px;font-size:12px;color:#8fa6c4;flex-wrap:wrap;background:#0e1b2a;border:1px solid #1d3049;border-radius:10px;}
/* ===== 登录/注册 ===== */
.auth-bar {display:flex;align-items:center;gap:10px;margin:0 0 12px;padding:10px 14px;font-size:12px;color:#8fa6c4;flex-wrap:wrap;
  background:linear-gradient(120deg,#0f1e30,#0d1927 60%);border:1px solid #1d3049;border-radius:10px;}
.auth-avatar {width:34px;height:34px;border-radius:10px;display:flex;align-items:center;justify-content:center;
  background:linear-gradient(160deg,#1e3a5b,#16283f);border:1px solid #2b4664;color:#8fb6d8;font-size:12.5px;font-weight:700;flex:0 0 auto;}
.auth-avatar.on {background:linear-gradient(160deg,#1d4c34,#123524);border-color:#2b6b47;color:#5ee693;}
.auth-id {display:flex;flex-direction:column;gap:2px;min-width:150px;}
.auth-name {color:#dbe9fb;font-size:13px;font-weight:600;}
.auth-sub {color:#6f8dac;font-size:11.5px;}
.auth-btn {background:linear-gradient(160deg,#2f6fd0,#2559a8);color:#fff;border:1px solid #3f8be0;border-radius:9px;
  padding:7px 16px;font-size:12.5px;font-weight:600;cursor:pointer;transition:.15s;}
.auth-btn:hover {filter:brightness(1.12);}
.auth-mask {position:fixed;inset:0;background:#04080ecc;display:flex;align-items:center;justify-content:center;z-index:9999;padding:20px;}
.auth-card {width:396px;max-width:100%;background:linear-gradient(170deg,#101d2d,#0b1420);border:1px solid #24405f;
  border-radius:16px;padding:20px 22px 18px;box-shadow:0 24px 70px #000000aa;}
.auth-mask.gate {background:radial-gradient(1100px 520px at 50% -12%, #14304f88, transparent 62%), radial-gradient(760px 420px at 96% 8%, #2a1b3d55, transparent 60%), #070c14;padding:22px;overflow:auto;}
.auth-mask.gate .auth-card {width:430px;border-color:#2b4c72;box-shadow:0 30px 80px #000000dd;}
.auth-mask.gate .auth-x {display:none;}
.auth-mask.gate .auth-hd {height:0;margin:0;padding:0;overflow:hidden;}
.gate-brand {display:none;}
.auth-mask.gate .gate-brand {display:block;margin:0 0 16px;padding-bottom:14px;border-bottom:1px solid #1b2d44;}
.gate-brand h2 {margin:0 0 6px;font-size:21px;font-weight:700;color:#eaf3ff;letter-spacing:.5px;}
.gate-brand h2 em {color:#6ec1ff;font-style:normal;}
.gate-brand p {margin:0;font-size:11.5px;color:#7d93b0;line-height:1.7;}

/* ===== 会员套餐 / 订单 / 激活 ===== */
.auth-steps {display:none;gap:6px;margin:0 0 14px;}
.auth-mask.gate .auth-steps {display:flex;}
.auth-steps .as {flex:1;text-align:center;font-size:11px;color:#5f7a96;padding:5px 0;border-radius:7px;background:#0b1624;border:1px solid #1a2c42;}
.auth-steps .as.on {color:#cfe6ff;background:#152c46;border-color:#3f8be0;}
.auth-steps .as.done {color:#7ee0a5;background:#0f2418;border-color:#2b6b47;}
.plan-grid {display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:9px;margin:0 0 12px;}
.plan-card {text-align:left;background:linear-gradient(165deg,#0e1a29,#0a1420);border:1px solid #1e344e;border-radius:12px;padding:11px 12px 12px;cursor:pointer;display:flex;flex-direction:column;gap:3px;transition:.15s;font-family:inherit;}
.plan-card:hover {border-color:#2f5a86;transform:translateY(-1px);}
.plan-card.on {border-color:#3f8be0;background:linear-gradient(165deg,#143050,#0d1b2b);box-shadow:0 0 0 1px #3f8be055;}
.pl-tag {font-size:10.5px;color:#7d93b0;}
.plan-card.on .pl-tag {color:#9fd0ff;}
.pl-name {font-size:13px;font-weight:700;color:#e6f0fb;}
.pl-price {font-size:19px;font-weight:700;color:#6ec1ff;font-variant-numeric:tabular-nums;letter-spacing:.3px;}
.pl-price i {font-size:12px;font-style:normal;margin-right:1px;color:#8fb6d8;}
.pl-desc {font-size:10.5px;line-height:1.6;color:#7d93b0;}
.plan-note {font-size:11px;color:#6f8dac;line-height:1.65;margin:0 0 10px;}
.plan-note b {color:#9fd0ff;}
.pay-box {background:#0a1522;border:1px solid #1d3049;border-radius:10px;padding:10px 12px;margin:0 0 12px;}
.pay-row {display:flex;justify-content:space-between;gap:10px;font-size:12px;color:#8fa6c4;padding:3px 0;}
.pay-row b {color:#dbe9fb;font-weight:600;font-variant-numeric:tabular-nums;}
.pay-row b.pay-amt {color:#ffcf6a;font-size:15px;}
.pay-qr {border:1px dashed #24405f;border-radius:10px;padding:14px 12px;text-align:center;margin:0 0 10px;background:#08111c;}
.pay-qr img {max-width:190px;border-radius:8px;}
.pay-qr span {display:block;font-size:12px;color:#8fa6c4;}
.pay-qr em {display:block;font-size:10.5px;color:#5f7a96;font-style:normal;margin-top:5px;line-height:1.6;}
.pay-qrs {display:flex;gap:14px;justify-content:center;flex-wrap:wrap;}
.pay-qr-item {text-align:center;}
.pay-qr-item b {display:block;font-size:11px;color:#9fd0ff;font-weight:600;margin-bottom:6px;}
.pay-qr-item img {width:160px;height:auto;object-fit:contain;background:#fff;padding:5px;border-radius:8px;}
.pay-hint {font-size:11.5px;color:#8fa6c4;text-align:center;margin:11px 0 0;line-height:1.75;}
.pay-hint b {color:#ffcf6a;font-variant-numeric:tabular-nums;}
.pay-ops {display:flex;align-items:center;gap:10px;margin:0 0 10px;}
.pay-copy {background:#122a42;border:1px solid #2b4c72;color:#bfe1ff;border-radius:8px;padding:6px 13px;font-size:11.5px;cursor:pointer;font-family:inherit;}
.pay-copy:hover {background:#173553;}
.pay-copy-tip {font-size:11px;color:#8ef0b6;}
.auth-go.ghost {background:linear-gradient(160deg,#17324d,#102338);border-color:#2b4c72;color:#bfe1ff;}
.plan-badge {font-size:11px;color:#8ef0b6;background:#0f2a1c;border:1px solid #2b6b47;border-radius:20px;padding:2px 9px;white-space:nowrap;}
.plan-badge.soon {color:#ffd479;background:#2a2110;border-color:#6b551f;}
.plan-badge.lv4 {color:#ffd479;background:#2a2110;border-color:#6b551f;}

.auth-hd {display:flex;align-items:center;justify-content:space-between;}
.auth-hd b {font-size:16px;color:#eaf3ff;}
.auth-x {background:none;border:none;color:#7d93b0;font-size:22px;line-height:1;cursor:pointer;padding:0 2px;}
.auth-x:hover {color:#ff8a8a;}
.auth-hintline {color:#7d93b0;font-size:11.5px;margin:6px 0 16px;}
.auth-field {margin-bottom:13px;}
.auth-field label {display:block;font-size:11.5px;color:#8fa6c4;margin-bottom:6px;letter-spacing:.3px;}
.auth-opt {color:#5f7a96;font-size:11px;margin-left:4px;}
.auth-row {display:flex;align-items:center;gap:8px;background:#0a1522;border:1px solid #1d3049;border-radius:10px;padding:0 10px;height:42px;}
.auth-row:focus-within {border-color:#3f8be0;box-shadow:0 0 0 2px #3f8be022;}
.auth-pre {color:#6f8dac;font-size:12.5px;border-right:1px solid #1d3049;padding-right:9px;}
.auth-in {flex:1;background:none;border:none;outline:none;color:#eaf3ff;font-size:14px;letter-spacing:.5px;font-family:inherit;height:40px;}
.auth-in::placeholder {color:#4f6a86;font-size:12.5px;letter-spacing:0;}
.auth-in.code {letter-spacing:4px;font-weight:600;font-size:15px;}
.auth-send {background:#16283f;color:#9fc4ee;border:1px solid #2b4664;border-radius:8px;padding:6px 10px;
  font-size:12px;cursor:pointer;white-space:nowrap;transition:.15s;}
.auth-send:hover:not(:disabled) {background:#1e3a5b;color:#dbe9fb;}
.auth-send:disabled {color:#5f7a96;cursor:not-allowed;border-color:#22354a;}
.auth-tip {font-size:11.5px;color:#6f8dac;line-height:1.7;min-height:34px;background:#0a1522;border:1px dashed #1d3049;
  border-radius:9px;padding:8px 10px;margin:2px 0 14px;word-break:break-all;}
.auth-tip .ok {color:#22c55e;font-weight:600;}
.auth-tip .err {color:#ff6b6b;}
.auth-tip .dev {color:#ffd166;font-weight:700;letter-spacing:1.5px;font-size:13.5px;}
.auth-go {width:100%;height:42px;border:none;border-radius:10px;cursor:pointer;font-size:14px;font-weight:700;color:#fff;
  background:linear-gradient(160deg,#2f6fd0,#2559a8);transition:.15s;}
.auth-go:hover {filter:brightness(1.1);}
.auth-go:disabled {background:#1d3049;color:#5f7a96;cursor:not-allowed;}
.auth-foot {color:#5f7a96;font-size:11px;text-align:center;margin-top:12px;line-height:1.6;}
.reg-bar .kw-box {width:180px;}
.reg-bar .kw-box.nick {width:130px;}
.reg-msg {color:#9fb6d4;}
.reg-msg .ok {color:#22c55e;font-weight:600;}
.reg-msg .err {color:#ff6b6b;}
.reg-stat {margin-left:auto;color:#7d93b0;}
.reg-stat b {color:#4da3ff;font-size:15px;font-variant-numeric:tabular-nums;}
.reg-list {margin:0 0 12px;padding:0;overflow:hidden;border-radius:10px;}
.reg-list table {margin:0;font-size:12.5px;}
.reg-list td code {color:#ffd166;}

.click-row {cursor:pointer;}
.up {color:#ff7b7b;font-weight:600;}
.dn {color:#4ade80;font-weight:600;}
.price-buy {color:#4ade80;font-weight:700;}
.price-stop {color:#ff7b7b;font-weight:600;}
.price-break {color:#4ade80;font-weight:600;}
.advise-ok {color:#4ade80;}
.advise-warn {color:#ffcc44;}
table.plan-tbl tbody tr:nth-child(even),
table.plan-tbl tbody tr:nth-child(odd) {background:transparent;}
table.plan-tbl tbody tr + tr td {border-top:1px dashed #16263a;}
table.plan-tbl td[rowspan] {vertical-align:middle;background:#0d1725;border-top:none;border-bottom:1px solid #1a2b40;}
table.plan-tbl td {padding:10px 12px;white-space:nowrap;}
table.plan-tbl tbody tr:hover td {background:#132439;}
table.plan-tbl tbody tr:hover td[rowspan] {background:#132439;}
.plan-tbl td.step-tag {color:#8fa6c4;font-weight:600;letter-spacing:.5px;}
.plan-tbl td.step-price {color:#eaf3ff;font-weight:700;}
.plan-tbl td.dist-up {color:#9fb6d4;}
.plan-tbl td.dist-dn {color:#4ade80;}
.signal-badge {display:inline-block;background:#123727;color:#5ee693;padding:3px 10px;border-radius:999px;font-weight:600;font-size:11.5px;border:1px solid #1e5a3d;}
/* ===== 重复出现角标 & 提示面板 ===== */
.rep-b {display:inline-block;margin-left:5px;padding:1px 6px;border-radius:6px;font-size:10.5px;font-weight:700;
  letter-spacing:.3px;vertical-align:1px;cursor:help;border:1px solid transparent;}
.rep-b.rep-lo {background:#1b2b3d;color:#8fb6d8;border-color:#2b435c;}
.rep-b.rep-mid {background:#2f2a10;color:#f5c451;border-color:#6b5320;}
.rep-b.rep-hi {background:#3a1414;color:#ff8a8a;border-color:#7c2b2b;}
.rep-panel {margin:12px 0 14px;border:1px solid #7c2b2b55;background:linear-gradient(180deg,#1a1013,#0f1521 70%);
  border-radius:12px;padding:0 14px;}
.rep-panel.open {padding-bottom:12px;}
.rep-head {display:flex;align-items:center;gap:10px;padding:11px 0;cursor:pointer;font-size:13px;color:#ffb4a6;flex-wrap:wrap;}
.rep-head b {color:#ff9b85;font-size:13.5px;}
.rep-head .cnt {background:#3a1414;border:1px solid #7c2b2b;color:#ff8a8a;border-radius:999px;padding:1px 9px;font-size:11.5px;}
.rep-head .note {font-size:11.5px;color:#8b98a8;}
.rep-head .fold {margin-left:auto;font-size:11.5px;color:#8b98a8;}
.rep-head:hover .fold {color:#dbe9fb;}
.rep-head.rep-hot {background:linear-gradient(90deg,#3a1414aa,#1a1013 60%);border-radius:9px;margin:0 -6px;padding-left:14px;padding-right:8px;}
.rep-head.rep-hot b {animation:repPulse 1.8s ease-in-out infinite;}
@keyframes repPulse {0%,100%{color:#ff9b85;}50%{color:#ffd9d1;}}
.rep-tbl-wrap {max-height:420px;overflow:auto;border:1px solid #3a2430;border-radius:9px;}
.rep-tbl-wrap table {width:100%;border-collapse:collapse;font-size:12px;background:#0d1520;}
.rep-tbl-wrap thead th {position:sticky;top:0;background:linear-gradient(180deg,#2a1218,#1c1216);color:#ffb4a6;
  font-weight:600;padding:8px 9px;text-align:left;white-space:nowrap;border-bottom:1px solid #3a2430;}
.rep-tbl-wrap tbody td {padding:7px 9px;border-bottom:1px solid #1d1a20;white-space:nowrap;color:#cfdcec;}
.rep-tbl-wrap tbody tr:nth-child(even) {background:#12131a;}
.rep-tbl-wrap tbody tr {cursor:pointer;}
.rep-tbl-wrap tbody tr:hover {background:#1c1a26;}
.rep-tbl-wrap tbody tr.hot td {background:#24101644;}
.rep-n {font-weight:700;color:#ff8a8a;}
.rep-n.s3 {color:#f5c451;}
.rep-ds {color:#8fa6c4;font-size:11.5px;}
.rep-none {color:#4c5a6b;}
.rep-sort-hint {font-size:11.5px;color:#8b98a8;padding:2px 0 8px;}
.rep-tools {display:flex;flex-wrap:wrap;align-items:center;gap:8px;padding:4px 0 8px;}
.rep-tools .rt-lbl {font-size:11.5px;color:#8b98a8;}
.rep-tools .rt-btn {background:#1a1420;border:1px solid #3a2430;color:#c9b3bd;border-radius:999px;
  padding:3px 11px;font-size:11.5px;cursor:pointer;transition:.15s;}
.rep-tools .rt-btn:hover {border-color:#7c2b2b;color:#ffd9cf;}
.rep-tools .rt-btn.on {background:#3a1414;border-color:#7c2b2b;color:#ff9b85;font-weight:600;}
.rep-tools .rt-tip {font-size:11.5px;color:#7d8fa6;margin-left:auto;}
/* ===== 历史命中行：当日快照详情弹层 ===== */
#histWrap tbody tr {cursor:pointer;}
#histWrap tbody tr:hover {background:#231d0e;}
.hm-mask {position:fixed;inset:0;background:#04070cd9;z-index:960;display:flex;align-items:center;justify-content:center;padding:18px;}
.hm-card {width:min(880px,97vw);max-height:90vh;overflow:auto;background:linear-gradient(180deg,#16202e,#0d1520);
  border:1px solid #2f6ea8;border-radius:14px;box-shadow:0 18px 50px #0009;}
.hm-head {display:flex;align-items:center;gap:10px;padding:14px 18px;border-bottom:1px solid #1f3550;
  font-size:15px;color:#dbe9fb;position:sticky;top:0;background:#16202e;border-radius:14px 14px 0 0;z-index:2;}
.hm-head .hm-x {margin-left:auto;cursor:pointer;color:#7f97b6;font-size:15px;padding:0 4px;}
.hm-head .hm-x:hover {color:#fff;}
.hm-body {padding:4px 18px 14px;}
.hm-row {display:flex;gap:10px;padding:7px 0;border-bottom:1px dashed #1c2c40;font-size:13px;}
.hm-row .k {width:96px;flex:0 0 96px;color:#7f97b6;}
.hm-row .v {color:#dce9f8;flex:1;word-break:break-all;}
.hm-sec {margin:12px 0 2px;font-size:12px;color:#7fb2e8;letter-spacing:.5px;
  border-left:3px solid #2f6ea8;padding-left:8px;}
.hm-grid {display:grid;grid-template-columns:repeat(auto-fit,minmax(168px,1fr));gap:2px 14px;margin:2px 0 4px;}
.hm-cell {display:flex;justify-content:space-between;gap:8px;padding:6px 0;border-bottom:1px dashed #1c2c40;font-size:12.5px;}
.hm-cell .ck {color:#7f97b6;white-space:nowrap;}
.hm-cell .cv {color:#dce9f8;text-align:right;word-break:break-all;}
.hm-tagline {display:flex;flex-wrap:wrap;gap:6px;}
.hm-dpast {border:1px solid #2a3f57;color:#9db4cd;border-radius:6px;padding:2px 7px;font-size:11.5px;}
.hm-dcur {border:1px solid #d9a441;color:#ffd166;background:#2a2210;border-radius:6px;padding:2px 7px;font-size:11.5px;}
.hm-foot {display:flex;align-items:center;gap:12px;padding:12px 18px;border-top:1px solid #1f3550;flex-wrap:wrap;}
.hm-btn {background:#16283c;border:1px solid #2f6ea8;color:#9ed0ff;border-radius:8px;padding:7px 14px;
  font-size:12.5px;cursor:pointer;}
.hm-btn:hover {background:#1d3c5b;color:#fff;}
.hm-tip {font-size:11.5px;color:#7d8fa6;}
.rep-tbl-wrap thead th {cursor:pointer;user-select:none;}
.rep-tbl-wrap thead th:hover {color:#ffd9cf;}
.rep-tbl-wrap thead th.sorted {color:#ffd166;}
.rep-tbl-wrap thead th.sorted::after {content:" ▲";font-size:9px;}
.rep-tbl-wrap thead th.sorted[data-asc="0"]::after {content:" ▼";}
th.col-rep {width:52px;text-align:center;}
.tag-now {display:inline-block;background:#123727;color:#5ee693;border:1px solid #1e5a3d;border-radius:999px;padding:1px 7px;font-size:10.5px;}
.tag-gone {display:inline-block;background:#1b2433;color:#7d93b0;border:1px solid #2b3b50;border-radius:999px;padding:1px 7px;font-size:10.5px;}
.empty {color:#7d93b0;padding:22px;text-align:center;}

.back-btn {display:inline-block;background:#16283f;color:#b9d0f2;padding:9px 18px;border-radius:9px;cursor:pointer;margin-bottom:16px;font-size:13px;border:1px solid #24405f;transition:.15s;}
.back-btn:hover {background:#22405f;color:#fff;border-color:#3f8be0;}
.tabs {margin:14px 0 18px;}
.tab {display:inline-block;padding:10px 20px;background:#0e1826;color:#8fa6c4;border:1px solid #1d2f47;border-radius:9px;cursor:pointer;margin-right:9px;font-size:13px;transition:.15s;}
.tab:hover {border-color:#2f5a86;color:#dbe9fb;}
.tab-on {background:linear-gradient(160deg,#1e3a5b,#16304c);color:#ffffff;border-color:#3f8be0;}

.profile-grid {display:grid;grid-template-columns:repeat(auto-fit,minmax(230px,1fr));gap:11px;margin:12px 0 24px;}
.pf-item {background:linear-gradient(160deg,#111c2b,#0e1725);border:1px solid #1d2f47;border-radius:10px;padding:11px 14px;}
.pf-k {font-size:11.5px;color:#7d93b0;margin-bottom:4px;letter-spacing:.5px;}
.pf-v {font-size:14px;color:#eaf3ff;font-weight:600;line-height:1.5;}
.intro-box {margin:12px 0 22px;}

.chart-legend {font-size:12px;color:#8fa6c4;margin-bottom:10px;line-height:2;}
.chart-legend span {margin-right:16px;white-space:nowrap;}
.chart-note {color:#6ec1ff;}
.tk-toolbar {display:flex;justify-content:space-between;align-items:center;gap:14px;flex-wrap:wrap;margin:0 0 14px;}
.tk-buy {display:flex;align-items:center;gap:9px;font-size:13px;color:#9fb6d4;flex-wrap:wrap;}
.tk-buy label {color:#cfe0f5;font-weight:600;}
.tk-buy input {width:128px;padding:6px 10px;background:#0b1726;border:1px solid #2b4563;color:#eaf3ff;border-radius:7px;font-size:13px;outline:none;}
.tk-buy input:focus {border-color:#4d84bd;background:#0e1e30;}
.tk-buy input::placeholder {color:#5c7593;}
.tk-tip {font-size:11.5px;color:#6b86a6;}
.tk-card {background:rgba(12,24,40,.62);border:1px solid #1e3350;border-radius:12px;padding:12px 14px 8px;margin-bottom:16px;}
.tk-head {display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:8px;}
.tk-tag {width:22px;height:22px;border-radius:50%;background:#17334f;color:#7fd0ff;font-size:12.5px;display:inline-flex;align-items:center;justify-content:center;flex:none;font-weight:600;}
.tk-head b {font-size:14.5px;color:#eaf3ff;letter-spacing:.4px;}
.tk-rule {font-size:12px;color:#93aecd;line-height:1.7;}
.tk-rule em {font-style:normal;font-weight:600;}
.tk-rule em.up {color:#34d399;}
.tk-rule em.dn {color:#f87171;}
.tk-gray {color:#6b86a6;}
.tk-metric {margin-left:auto;font-size:12px;color:#ffd166;white-space:nowrap;font-variant-numeric:tabular-nums;}
.tk-sub {font-size:11.5px;color:#7d93b0;padding:1px 8px;border:1px solid #24395a;border-radius:20px;white-space:nowrap;}
.zoom-bar {display:flex;align-items:center;gap:8px;margin:0 0 12px;font-size:12px;color:#8fa6c4;flex-wrap:wrap;}
.zoom-lbl {margin-right:2px;color:#7d93b0;}
.zoom-btn {background:#132239;color:#9fb6d4;border:1px solid #24405f;border-radius:8px;padding:5px 14px;cursor:pointer;font-size:12.5px;transition:.15s;user-select:none;}
.zoom-btn:hover {background:#1b3552;color:#e6edf7;border-color:#31577f;}
.zoom-btn.zoom-on {background:linear-gradient(180deg,#1e4d7a,#173753);color:#eaf3ff;border-color:#3f8be0;box-shadow:0 0 0 1px #3f8be055;}
.zoom-tip {color:#6f8dac;}
#cv {width:100%;max-width:1500px;border:1px solid #1f3550;border-radius:12px;background:#0a1220;box-shadow:0 8px 24px #00000055;}

.tag-pick {cursor:pointer;transition:.15s;}
.tag-pick:hover {filter:brightness(1.4);}
.tag-on {outline:2px solid #ffffff88;outline-offset:1px;box-shadow:0 0 12px #ffffff33;}
.legend .note {color:#6f87a6;margin-left:8px;}
.history-bar {display:flex;flex-wrap:wrap;align-items:center;gap:8px 14px;margin:0 0 16px;padding:10px 16px;background:linear-gradient(90deg,#101e2e,#0d1622 80%);border:1px solid #1f3550;border-radius:10px;font-size:13px;color:#9fb6d4;}
.history-bar .hb-lbl {color:#7f97b6;font-weight:600;}
.history-bar a {color:#6ec1ff;text-decoration:none;padding:2px 9px;border:1px solid #1e3f60;border-radius:999px;background:#0e2137;transition:.15s;}
.history-bar a:hover {background:#153252;border-color:#2f6ea8;}
.history-bar .hb-cur {color:#f5c451;font-weight:700;padding:2px 9px;border:1px solid #6b5320;border-radius:999px;background:#2a2408;}
/* —— 表格 / 图表 横向滚动容器（窄屏必需） —— */
.tbl-wrap {overflow-x:auto;-webkit-overflow-scrolling:touch;margin:10px 0 20px;border-radius:10px;}
.tbl-wrap table {margin:0;}
.chart-scroll {overflow-x:auto;-webkit-overflow-scrolling:touch;}

/* —— 自动更新状态 —— */
.auto-tip {color:#6b86a6;font-size:11.5px;margin-top:3px;}
.auto-tip b {color:#4ade80;font-weight:600;}

/* —— 手机 / 窄屏适配 —— */
@media (max-width: 900px) {
body {padding:10px 10px 56px;font-size:13px;}
.hero {flex-direction:column;padding:14px;gap:8px;border-radius:12px;}
.hero h1 {font-size:18px;margin-bottom:6px;}
.hero-sub {font-size:12px;line-height:1.85;}
.hero-time {text-align:left;white-space:normal;padding-top:0;font-size:11.5px;line-height:1.7;}
.cards {grid-template-columns:repeat(auto-fit,minmax(98px,1fr));gap:8px;}
.card {padding:10px;border-radius:10px;}
.card-num {font-size:19px;letter-spacing:0;}
.card-lbl {font-size:10.5px;line-height:1.4;}
.reg-bar {flex-wrap:wrap;gap:8px;padding:8px 10px;font-size:12px;}
.auth-bar {flex-wrap:wrap;gap:8px;padding:8px 10px;font-size:12px;}
.auth-bar .auth-id {min-width:0;flex:1 1 100%;order:2;}
.auth-bar .auth-avatar {order:1;}
.auth-bar .auth-btn {order:1;margin-left:auto;}
.auth-bar #authOut {order:2;}
.auth-bar #regStat {order:3;margin-left:0;}
.auth-bar .scheme-btn {order:3;}
.auth-bar #regMsg {order:4;flex:1 1 100%;font-size:11.5px;}
.auth-card {width:100%;max-width:380px;padding:18px 16px 16px;}
.pay-row {gap:6px;}
.pay-row b {min-width:0;overflow-wrap:anywhere;text-align:right;}
.auth-hd b {font-size:15px;}
.auth-hintline {font-size:11px;margin:5px 0 13px;}
.filter-bar {flex-wrap:wrap;gap:8px;padding:8px 10px;font-size:12px;border-radius:8px;}
.history-bar {flex-wrap:wrap;gap:6px;}
table {font-size:12px;min-width:940px;}
table th, table td {padding:6px 8px;}
table.plan-tbl {font-size:12px;min-width:1080px;}
table.plan-tbl td {padding:7px 8px;}
h3 {font-size:14px;margin-top:14px;}
.tab {padding:7px 12px;font-size:12.5px;}
.pf-item {padding:9px 10px;}
.pf-v {font-size:12.5px;}
.tk-toolbar {gap:10px;}
.tk-buy {font-size:12px;width:100%;}
.tk-buy input {width:104px;}
.tk-head {gap:7px;}
.tk-rule {font-size:11.5px;width:100%;}
.tk-metric {margin-left:0;font-size:11.5px;white-space:normal;}
.chart-legend {font-size:11px;line-height:1.9;}
.chart-legend span {margin-right:10px;}
.zoom-bar {gap:6px;font-size:11.5px;}
.zoom-btn {padding:4px 10px;font-size:12px;}
canvas {max-width:none;}
}

/* ===== 第三界面：综合研判智能体 ===== */
.ai-wrap {display:flex;flex-direction:column;gap:15px;}
.ai-head {display:flex;gap:20px;align-items:center;flex-wrap:wrap;background:linear-gradient(135deg,#10243a,#0d1a2a 72%);border:1px solid #24405f;border-left:3px solid #6ec1ff;border-radius:14px;padding:16px 20px;}
.ai-score {display:flex;flex-direction:column;align-items:center;justify-content:center;min-width:108px;padding-right:18px;border-right:1px dashed #1f3550;}
.ai-score b {font-size:36px;line-height:1.1;color:#6ec1ff;font-variant-numeric:tabular-nums;}
.ai-score span {font-size:11px;color:#7d93b0;letter-spacing:1.2px;margin-top:4px;}
.ai-verdict {flex:1;min-width:300px;}
.ai-badge {display:inline-block;padding:3px 13px;border-radius:999px;font-size:12px;font-weight:600;margin-bottom:9px;letter-spacing:.5px;}
.ai-badge.strong {color:#4ade80;background:#0d2a1d;border:1px solid #1e5a3d;}
.ai-badge.mid {color:#ffd166;background:#2a2408;border:1px solid #6b5320;}
.ai-badge.weak {color:#ff8a8a;background:#301416;border:1px solid #5a2226;}
.ai-say {font-size:13.5px;line-height:1.95;color:#d7e5f6;}
.ai-say em {font-style:normal;color:#6ec1ff;font-weight:600;}
.ai-dims {display:grid;grid-template-columns:repeat(auto-fit,minmax(252px,1fr));gap:11px;}
.ai-dim {background:#0e1826;border:1px solid #1d2f47;border-radius:10px;padding:11px 14px;}
.ai-dim-top {display:flex;justify-content:space-between;align-items:baseline;font-size:12.5px;color:#9fb6d4;margin-bottom:7px;}
.ai-dim-top b {color:#eaf3ff;font-weight:700;font-variant-numeric:tabular-nums;}
.ai-bar {height:7px;background:#132133;border-radius:99px;overflow:hidden;}
.ai-bar i {display:block;height:100%;border-radius:99px;background:linear-gradient(90deg,#1f6fd0,#6ec1ff);}
.ai-bar i.g {background:linear-gradient(90deg,#1c7a4d,#4ade80);}
.ai-bar i.y {background:linear-gradient(90deg,#8a6c14,#ffd166);}
.ai-bar i.r {background:linear-gradient(90deg,#7a2020,#ff7b7b);}
.ai-dim-note {font-size:11.5px;color:#7288a7;margin-top:7px;line-height:1.65;}
.ai-cols {display:grid;grid-template-columns:1fr 1fr;gap:13px;}
.ai-panel {background:#0d1725;border:1px solid #1d2f47;border-radius:12px;padding:14px 18px;}
.ai-panel h4 {font-size:13.5px;color:#c9dcf3;margin-bottom:10px;font-weight:600;letter-spacing:.4px;}
.ai-li {font-size:12.5px;line-height:1.85;color:#a9c4e8;padding:6px 0;border-bottom:1px dashed #16263a;display:flex;gap:9px;}
.ai-li:last-child {border-bottom:none;}
.ai-li .k {flex:0 0 76px;color:#6ec1ff;font-weight:600;}
.ai-li.good .k {color:#4ade80;}
.ai-li.warn .k {color:#ffcc44;}
.ai-li.bad .k {color:#ff7b7b;}
.ai-plan {display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:9px;}
.ai-plan div {background:#0b1523;border:1px solid #1a2b40;border-radius:9px;padding:9px 12px;}
.ai-plan .kl {font-size:11px;color:#7d93b0;letter-spacing:.4px;}
.ai-plan .vl {font-size:14.5px;font-weight:700;color:#eaf3ff;margin-top:3px;font-variant-numeric:tabular-nums;}
.ai-chat {background:#0b1523;border:1px solid #1d2f47;border-radius:12px;padding:14px 18px;}
.ai-quick {display:flex;gap:7px;flex-wrap:wrap;margin:10px 0 12px;}
.ai-qbtn {background:#132239;color:#9fb6d4;border:1px solid #24405f;border-radius:99px;padding:6px 13px;cursor:pointer;font-size:12px;transition:.15s;}
.ai-qbtn:hover {background:#1b3552;color:#e6edf7;border-color:#3f8be0;}
.ai-log {max-height:470px;overflow-y:auto;display:flex;flex-direction:column;gap:9px;padding:4px 2px;}
.ai-msg {max-width:84%;padding:10px 14px;border-radius:12px;font-size:12.5px;line-height:1.95;}
.ai-msg.u {align-self:flex-end;background:#1b3552;color:#e6edf7;border:1px solid #2b5687;}
.ai-msg.a {align-self:flex-start;background:#0f2338;color:#cfe0f5;border:1px solid #1e3f60;}
.ai-msg.a b {color:#6ec1ff;}
.ai-input {display:flex;gap:8px;margin-top:12px;}
.ai-input input {flex:1;background:#0f1c2c;color:#e6edf7;border:1px solid #24405f;border-radius:9px;padding:9px 12px;font-size:13px;outline:none;}
.ai-input input:focus {border-color:#3a6fa3;box-shadow:0 0 0 2px rgba(58,111,163,.18);}
.ai-sub-h {font-size:11px;color:#7d93b0;letter-spacing:.5px;margin:10px 0 2px;padding-top:9px;border-top:1px solid #1d3049;}
.ai-meta {font-size:11.5px;color:#7288a7;line-height:1.85;padding:0 2px;}
.ai-empty {color:#7d93b0;font-size:12.5px;line-height:1.9;padding:10px 0;}
@media (max-width:900px){
.ai-cols {grid-template-columns:1fr;}
.ai-head {gap:12px;}
.ai-score {border-right:none;padding-right:0;}
.ai-plan {grid-template-columns:repeat(2,minmax(0,1fr));}
}
/* 无门模式：付费门整体关闭，双击打开直接进看板 */
.auth-bar, .reg-list, .auth-mask {display:none !important;}
</style>
</head>
<body>
<div id="listView">
<div class="hero">
<div>
<h1>猎手 <em>TQA</em> <span class="h1tag">20/55 突破看板</span></h1>
<div class="hero-sub">
数据日期 <b>__DATA_DATE__</b>（收盘定盘）　·　扫描 <b>__SCANNED__</b> 只　·　命中 <b>__COUNT__</b> 只
</div>
</div>
<div class="hero-time">
增量规则：每单元风险 __RISK__%<br>
资金基数 __CAPITAL__ 元<br>
导出 __GEN_TIME__
<div class="auto-tip" id="autoTip">自动更新：检查中…</div>
</div>
</div>

<div class="auth-bar">
<span class="auth-avatar" id="authAvatar">未</span>
<div class="auth-id">
<div class="auth-name" id="authName">未登录</div>
<div class="auth-sub" id="authSub">手机号 + 短信验证码登录，首次自动注册</div>
<span class="plan-badge" id="planBadge" style="display:none">—</span>
</div>
<button type="button" class="auth-btn" id="authBtn" onclick="openAuth()">登录 / 注册</button>
<button type="button" class="scheme-btn" id="authOut" onclick="doLogout()" style="display:none">退出登录</button>
<span class="reg-msg" id="regMsg">—</span>
<span class="reg-stat" id="regStat">已注册 <b>—</b> 人</span>
<button type="button" class="scheme-btn" id="regBtn" onclick="toggleRegList()">注册人员</button>
</div>
<div class="reg-list" id="regList" style="display:none"></div>

<div class="auth-mask" id="authMask" style="display:none">
<div class="auth-card">
<div class="gate-brand"><h2>猎手 <em>TQA</em></h2><p>20/55 突破看板 · 登录后查看今日突破信号、加仓计划与综合研判；首次登录自动建号。</p></div>
<div class="auth-steps" id="authSteps"><span class="as on" id="as1" onclick="stepTo(1)">① 选套餐</span><span class="as" id="as2" onclick="stepTo(2)">② 手机号</span><span class="as" id="as3">③ 支付开通</span></div>
<div id="stepPlan">
__PLAN_CARDS__
<div class="plan-note" id="planNote">四个套餐都只提供数据与工具，不构成投资建议；开通后按到期日自动失效。</div>
<button type="button" class="auth-go" id="planNext" onclick="stepTo(2)">下一步：填手机号</button>
</div>
<div class="auth-hd">
<b id="authTitle">登录 / 注册</b>
<button type="button" class="auth-x" onclick="closeAuth()">×</button>
</div>
<div id="stepAcct" style="display:none">
<div class="auth-hintline">手机号加短信验证码，未注册的号码验证通过后自动建号</div>
<div class="auth-field">
<label>手机号</label>
<div class="auth-row"><span class="auth-pre">+86</span>
<input id="aPhone" class="auth-in" type="tel" inputmode="numeric" maxlength="11" placeholder="11 位手机号"
 oninput="this.value=this.value.replace(/[^0-9]/g,'')" onkeydown="if(event.key==='Enter'){sendCode();}"></div>
</div>
<div class="auth-field">
<label>验证码</label>
<div class="auth-row">
<input id="aCode" class="auth-in code" type="tel" inputmode="numeric" maxlength="6" placeholder="6 位数字"
 oninput="this.value=this.value.replace(/[^0-9]/g,'')" onkeydown="if(event.key==='Enter'){doAuth();}">
<button type="button" class="auth-send" id="aSend" onclick="sendCode()">获取验证码</button>
</div>
</div>
<div class="auth-field">
<label>昵称 <span class="auth-opt">选填，首次注册时用</span></label>
<div class="auth-row"><input id="aNick" class="auth-in" maxlength="12" placeholder="怎么称呼你"></div>
</div>
<div class="auth-tip" id="aTip">验证码 5 分钟内有效，同一号码 60 秒只能发一次</div>
<button type="button" class="auth-go" id="aGo" onclick="doAuth()">登录 / 注册</button>
<div class="auth-foot" id="aFoot">登录状态只保存在这台电脑上，不上传任何行情或持仓数据</div>
</div><!-- /stepAcct -->
<div id="stepPay" style="display:none">
<div class="pay-box">
<div class="pay-row"><span>订单号</span><b id="payNo">—</b></div>
<div class="pay-row"><span>套餐</span><b id="payPlan">—</b></div>
<div class="pay-row"><span>应付</span><b class="pay-amt" id="payAmt">—</b></div>
<div class="pay-row"><span>状态</span><b id="payStat">待支付</b></div>
</div>
<div class="pay-qr" id="payQr"></div>
<div class="pay-ops"><button type="button" class="pay-copy" onclick="copyOrder()">复制订单号</button><span class="pay-copy-tip" id="payCopyTip"></span></div>
<div class="auth-tip" id="payTip">转账备注订单号，付完点「我已支付」。</div>
<button type="button" class="auth-go" id="payBtn" onclick="markPaid()">我已支付</button>
<div class="auth-field" style="margin-top:12px">
<label>激活码 <span class="auth-opt">服务端确认后填这里</span></label>
<div class="auth-row"><input id="aKey" class="auth-in" placeholder="HG-BASIC-000000" maxlength="24"></div>
</div>
<button type="button" class="auth-go ghost" id="actBtn" onclick="doActivate()">激活并进入看板</button>
</div>

</div>
</div>

<div class="cards">__CARDS__</div>
<div class="tip-line" style="margin:8px 2px 0">卡片可多选（如「上交所」+「换手率 ≥ 5%」+「55日突破」叠加），标签也可多选；再点一次取消该条件，点「清除筛选」全部复位。</div>
__REP_PANEL__
__MOVE_PANEL__
<div class="history-bar">__HISTORY__</div>
<div class="filter-bar" id="filterBar" style="display:none">
<span id="filterTxt">—</span>
<button type="button" onclick="clearFilter()">清除筛选</button>
</div>
<div class="search-bar">
<span class="sb-lbl">快速查找</span>
<input type="search" id="kwBox" class="kw-box" placeholder="代码 / 简称 / 拼音首字母，如 920021 / 流金 / LJKJ" oninput="applyFilter()">
<button type="button" class="scheme-btn" onclick="clearKw()">清空</button>
<span style="color:#6f8dac">（今日名单 + 近 30 个交易日历史命中一起查；留空即恢复）</span>
</div>
<div class="hist-wrap" id="histWrap" style="display:none"></div>
<div class="scheme-bar">
<span class="sb-lbl">筛选方案</span>
<button type="button" class="scheme-btn" onclick="saveScheme()">保存当前筛选</button>
<select class="scheme-sel" id="schemeSel" onchange="loadScheme(this.value)"><option value="">（选择已保存方案）</option></select>
<button type="button" class="scheme-btn" onclick="deleteScheme()">删除所选</button>
<span style="color:#6f8dac">（存在本浏览器本地，换电脑/清缓存会丢）</span>
</div>

<div class="warn-bar">
加仓规则：首仓价 = 被突破的前高（55日突破取 55 日高、20日突破取 20 日高；当日跳空高开则按开盘价），之后每上涨 0.5×ATR 加 1 个 Unit，最多 4 个 Unit，四档等风险（1,1,1,1）。<br>
首仓止损 = 入场价 − 2×ATR；加满后整仓止损 = 最后一档入场价 − 2×ATR（每加一档，前档止损随之上移）。<br>
<b>A股 T+1：</b>当日买入的仓位当日不能卖出。进场当天若收盘已跌破止损，只能次日开盘执行，实际亏损可能大于 2×ATR；本页信号按当日收盘数据计算，若次日才建仓，请用次日实际成交价重算首仓价与止损。本页仅供研究参考，不构成投资建议。
</div>

<div class="legend">
<b>标签说明</b><span class="note">（可多选：点一次选中，再点一次取消；多个标签为「或」关系）</span><br>
<span class="tag-good tag-pick" data-tag="坑底横盘" onclick="filterTag(this)">✔坑底横盘</span>
<span class="tag-good tag-pick" data-tag="连续小涨" onclick="filterTag(this)">✔连续小涨</span>
<span class="tag-good tag-pick" data-tag="急跌无量洗盘" onclick="filterTag(this)">✔急跌无量洗盘</span>
<span class="tag-good tag-pick" data-tag="趋势向上" onclick="filterTag(this)">✔趋势向上</span>
<span class="tag-good tag-pick" data-tag="低热度" onclick="filterTag(this)">✔低热度</span>
<span class="tag-good tag-pick" data-tag="回调阴线" onclick="filterTag(this)">✔回调阴线</span>
<span class="tag-good tag-pick" data-tag="突破10日新高" onclick="filterTag(this)">✔突破10日新高</span>
<span class="tag-good tag-pick" data-tag="突破55日新高" onclick="filterTag(this)">✔突破55日新高</span>
<span class="tag-bad tag-pick" data-tag="连续大涨" onclick="filterTag(this)">⚠连续大涨</span>
<span class="tag-bad tag-pick" data-tag="放量急跌" onclick="filterTag(this)">⚠放量急跌</span>
<span class="tag-bad tag-pick" data-tag="阴跌走弱" onclick="filterTag(this)">⚠阴跌走弱</span>
<span class="tag-bad tag-pick" data-tag="短线急冲" onclick="filterTag(this)">⚠短线急冲</span>
<span class="tag-none tag-pick" data-tag="__none__" onclick="filterTag(this)">无匹配</span>
</div>

<h3>一、全部突破信号（点卡片或标签筛选，结果始终平铺一张表）</h3>
<div class="tip-line">首仓价 = 被突破的前高（55日突破取 55 日高、20日突破取 20 日高；跳空高开取当日开盘价）　·　首仓止损 = 首仓价 − 2×ATR　·　加满止损 = 第 4 档价 − 2×ATR　·　点任意一行可看完整加仓计划、均线图与综合研判</div>
__SECTIONS__

<h3>二、持仓监控（20日离场线）</h3>
<div class="tbl-wrap"><table>
<thead><tr>
<th>板块</th><th>代码</th><th>名称</th><th>现价</th><th>20日离场线</th><th>状态</th>
</tr></thead>
<tbody>__POS_ROWS__</tbody>
</table></div>

</div><!-- /listView -->

<!-- 历史命中行：点击弹出当日快照详情 -->
<div id="histModal" class="hm-mask" style="display:none" onclick="if(event.target===this){closeHist()};">
<div class="hm-card">
<div class="hm-head">
<span id="hmTitle">历史快照</span>
<span class="hm-x" onclick="closeHist()">✕</span>
</div>
<div class="hm-body" id="hmBody"></div>
<div class="hm-foot">
<button class="hm-btn" id="hmDayBtn" onclick="histOpenDay()">在该日看板里看 K 线（新窗口）→</button>
<button class="hm-btn" id="hmTodayBtn" style="display:none" onclick="histGoToday()">看该股今日详情 →</button>
<span class="hm-tip">快照为当日收盘归档的完整字段（价格/ATR/四档计划/止损/离场线/量价）；K 线与综合研判在当日存档看板里。</span>
</div>
</div>
</div>

<div id="detailView" style="display:none">
<div class="back-btn" onclick="showList()">← 返回列表</div>
<h2 id="dvTitle">个股详情</h2>
<div class="tabs">
<span class="tab tab-on" id="tabBtnInfo" onclick="switchTab('info')">① 个股资料</span>
<span class="tab" id="tabBtnChart" onclick="switchTab('chart')">② 5/10/20/55/360日均线图</span>
<span class="tab" id="tabBtnAI" onclick="switchTab('ai')">③ 综合研判智能体</span>
</div>

<div id="tabInfo">
<h3>个股资料</h3>
<div class="profile-grid" id="profileBody"></div>
<h3>公司简介</h3>
<div class="pf-item intro-box"><div class="pf-v" id="dvIntro" style="font-weight:400;line-height:1.95;font-size:13px;color:#cfe0f5">—</div></div>
<h3>十大股东</h3>
<div class="tbl-wrap"><table>
<thead><tr><th>序号</th><th>股东名称</th><th>持股数量(股)</th><th>持股比例(%)</th><th>股本性质</th></tr></thead>
<tbody id="holderBody"><tr><td colspan="5" class="empty">—</td></tr></tbody>
</table></div>
<h3>加仓计划表（按档位逐行：第一档 → 第四档）</h3>
<div class="tbl-wrap">
<table class="plan-tbl">
<thead><tr>
<th>板块</th><th>代码</th><th>名称</th><th>现价</th>
<th>档位</th><th>触发价</th><th>距现价</th><th>本档股数</th><th>本档金额(元)</th>
<th>累计股数</th><th>累计金额(元)</th><th>本档止损</th>
<th>加满均价</th><th>占用资金</th><th>占资金比</th><th>操作建议</th>
</tr></thead>
<tbody id="detailBody"><tr><td colspan="16" class="empty">点击上方任一股票行查看加仓计划</td></tr></tbody>
</table>
</div>
</div><!-- /tabInfo -->

<div id="tabChart" style="display:none">
<div class="tk-toolbar">
<div class="tk-buy">
<label for="buyPx">我的买入价</label>
<input id="buyPx" type="number" step="0.01" min="0" placeholder="例如 9.50" oninput="setBuy(this.value)" onchange="setBuy(this.value)">
<span class="tk-tip">输入后两张图都会画出这条价线，并算出距上下轨的幅度</span>
</div>
<div class="zoom-bar">
<span class="zoom-lbl">放大</span>
<span class="zoom-btn zoom-on" data-z="1" onclick="setZoom(1)">1×</span>
<span class="zoom-btn" data-z="2" onclick="setZoom(2)">2×</span>
<span class="zoom-btn" data-z="5" onclick="setZoom(5)">5×</span>
<span class="zoom-btn" data-z="10" onclick="setZoom(10)">10×</span>
<span class="chart-note" style="margin:0">2026-09-10 起 · <b id="barCount">0</b> 个交易日</span>
</div>
</div>

<div class="tk-card">
<div class="tk-head">
<span class="tk-tag">1</span><b>55 日图</b><span class="tk-sub">长线 · 系统二</span>
<span class="tk-rule">买入线 <em class="up">55 日最高</em>　离场线 <em class="dn">20 日最低</em>　<span class="tk-gray">无过滤</span></span>
<span class="tk-metric" id="metricS2"></span>
</div>
<div class="chart-legend">
<span style="color:#34d399">━ 55 日买入线</span>
<span style="color:#f87171">━ 20 日离场线</span>
<span style="color:#ff5c5c">■ 涨</span>
<span style="color:#22c55e">■ 跌</span>
<span style="color:#ffd166">■ MA5</span>
<span style="color:#6ec1ff">■ MA10</span>
<span style="color:#c77dff">■ MA20</span>
<span style="color:#60e080">■ MA55</span>
<span style="color:#ff7777">■ MA360</span>
<span style="color:#8ea8c8">▮ 成交量（万手）</span>
</div>
<div class="chart-scroll"><canvas id="cvS2" width="1500" height="520"></canvas></div>
</div>

<div class="tk-card">
<div class="tk-head">
<span class="tk-tag">2</span><b>20 日图</b><span class="tk-sub">短线 · 系统一</span>
<span class="tk-rule">买入线 <em class="up">20 日最高</em>（突破为信号，需人工按过滤规则确认）　离场线 <em class="dn">10 日最低</em></span>
<span class="tk-metric" id="metricS1"></span>
</div>
<div class="chart-legend">
<span style="color:#34d399">━ 20 日买入线</span>
<span style="color:#f87171">━ 10 日离场线</span>
<span style="color:#ff5c5c">■ 涨</span>
<span style="color:#22c55e">■ 跌</span>
<span style="color:#ffd166">■ MA5</span>
<span style="color:#6ec1ff">■ MA10</span>
<span style="color:#c77dff">■ MA20</span>
<span style="color:#60e080">■ MA55</span>
<span style="color:#ff7777">■ MA360</span>
<span style="color:#8ea8c8">▮ 成交量（万手）</span>
</div>
<div class="chart-scroll"><canvas id="cvS1" width="1500" height="520"></canvas></div>
</div>
</div><!-- /tabChart -->

<div id="tabAI" style="display:none">
<h3>综合研判智能体<span class="ai-sub" style="font-size:11.5px;color:#7288a7;font-weight:400;margin-left:8px">离线规则引擎：只用本看板已抓到的行情与基本面逐项计算，结论是研究参考，不是买卖指令</span></h3>
<div class="ai-wrap">

<div class="ai-head">
<div class="ai-score"><b id="aiScore">—</b><span>综合分 / 100</span></div>
<div class="ai-verdict">
<span class="ai-badge mid" id="aiBadge">—</span>
<div class="ai-say" id="aiSay">—</div>
</div>
</div>

<div class="ai-meta" id="aiMeta">—</div>
<div class="ai-dims" id="aiDims"></div>

<div class="ai-cols">
<div class="ai-panel"><h4>证据链 · 逐项可复算</h4><div id="aiEvid"></div></div>
<div class="ai-panel"><h4>风险项与失效条件</h4><div id="aiRisk"></div><div class="ai-meta">A股 T+1：当日买入的仓位当日不能卖出；进场当天若收盘已跌破止损，只能次日开盘执行，实际亏损可能大于 2×ATR。本页按当日收盘数据计算，次日建仓请按实际成交价重算首仓价与止损。</div></div>
</div>

<div class="ai-panel">
<h4>海龟纪律位（由本股数据换算，属看板既定规则，不构成交易指令）<span style="float:right;font-weight:400"><button type="button" class="scheme-btn" onclick="aiCopy()">复制研判</button></span></h4>
<div class="ai-plan" id="aiPlan"></div>
</div>

<div class="ai-chat">
<h4>问它 · 基于本股数据即时作答</h4>
<div class="ai-quick" id="aiQuick"></div>
<div class="ai-log" id="aiLog"></div>
<div class="ai-input">
<input id="aiAsk" placeholder="试着问：风险在哪 / 怎么分批 / 离场线设哪 / 同板块比一下 / 数据可信吗" onkeydown="if(event.key==='Enter')aiSend()">
<button type="button" class="scheme-btn" onclick="aiSend()">发送</button>
</div>
</div>

</div>
</div><!-- /tabAI -->

</div><!-- /detailView -->

<script>
var rawData = __RAW_DATA__;
var HIST = __HIST_DATA__;
var DATA_DATE = "__DATA_DATE__";
/* ===== 重复出现：code -> {k:历史次数, ds:[日期], n, b}，合计次数 = k + 1（含今日）===== */
var REP = {};
(function(){
    (HIST.rep || []).forEach(function(x){ if(x && x.c){ REP[String(x.c)] = x; } });
})();
function _repTotal(code){
    var x = REP[String(code)];
    return x ? ((x.k || 0) + 1) : 1;
}
function _repBadge(code){
    var t = _repTotal(code);
    if(t < 2){ return ""; }
    var x = REP[String(code)] || {}, lvl = t >= 5 ? "hi" : (t >= 3 ? "mid" : "lo");
    var ds = (x.ds || []).slice(0, 6).map(function(d){ return String(d).slice(5); }).join(" / ");
    var tip = "近 " + (HIST.days || 0) + " 个交易日累计出现 " + t + " 次（含今日）　历史：" + ds;
    return "<span class='rep-b rep-" + lvl + "' title='" + esc(tip) + "'>重" + t + "</span>";
}
function toggleRep(){
    var p = document.getElementById("repPanel"), b = document.getElementById("repBody"),
        f = document.getElementById("repFold");
    if(!p || !b){ return; }
    var open = b.style.display === "none";
    b.style.display = open ? "block" : "none";
    if(open){ p.classList.add("open"); } else { p.classList.remove("open"); }
    if(f){ f.innerHTML = open ? "收起明细 ▴" : "展开明细 ▾"; }
}
function repFilter(btn, minv){
    Array.prototype.forEach.call(document.querySelectorAll("#repBody .rt-btn"), function(b){
        b.classList.remove("on");
    });
    if(btn){ btn.classList.add("on"); }
    var rows = document.querySelectorAll("#repBody tbody tr");
    var shown = 0;
    Array.prototype.forEach.call(rows, function(tr){
        var c = tr.cells[0];
        var t = c ? parseFloat(c.dataset.v || "0") : 0;
        var ok = t >= minv;
        tr.style.display = ok ? "" : "none";
        if(ok){ shown++; }
    });
    var tip = document.querySelector("#repBody .rt-tip");
    if(tip){ tip.innerHTML = (minv ? ("已筛出 " + shown + " 只 ≥" + minv + " 次") : ("共 " + shown + " 只")) + "　·　点表头可排序"; }
}
/* 重算「重复出现」各种计数：历史条/HIST 被就地刷新后，面板数字仍与数据一致 */
function syncRepHead(){
    var tot = 0, m3 = 0, h5 = 0;
    (rawData || []).forEach(function(d){
        var t = _repTotal(d.ts_code);
        if(t >= 2){ tot++; if(t >= 5){ h5++; } else if(t >= 3){ m3++; } }
    });
    var b = document.querySelector("#repPanel .rep-head b");
    if(b){ b.textContent = tot + " 只"; }
    var n = document.querySelector("#repPanel .rep-head .note");
    if(n){
        n.textContent = "近 " + (HIST.days || 0) + " 个交易日（" + (HIST.from || "—") + " ~ " +
            (HIST.to || "—") + "，不含今日）反复上榜　·　3–4 次 " + m3 + " 只　·　≥5 次 " + h5 + " 只";
    }
    var btns = document.querySelectorAll("#repBody .rt-btn");
    if(btns.length >= 3){
        btns[0].textContent = "全部 " + tot;
        btns[1].textContent = "≥3 次 " + (m3 + h5);
        btns[2].textContent = "≥5 次 " + h5;
    }
    var card = document.querySelector('.card[data-f="rep"] .card-num');
    if(card){ card.textContent = tot; }
    var tip = document.querySelector("#repBody .rt-tip");
    if(tip){ tip.innerHTML = "共 " + tot + " 只　·　点表头可排序"; }
}
function renderTags(tags){
    if(!tags || !tags.length){return '<span class="tag-none">无匹配</span>';}
    return tags.map(function(t){
        var k = (t && t.k) ? t.k : "none";
        var x = (t && t.t) ? t.t : String(t);
        return '<span class="tag-' + k + '">' + x + '</span>';
    }).join(" ");
}
var sel = {ex:{}, bd:{}, tb:{}, sig:{}, pick:false, rep:false, tags:{}};
var FILTER_LABEL = {
    "ex:上交所": "上交所", "ex:深交所": "深交所", "ex:北交所": "北交所",
    "bd:科创": "科创板", "bd:创业": "创业板",
    "tb:0": "换手率 ≥ 5%", "tb:1": "换手率 &lt; 5%",
    "sig:1": "20日突破", "sig:2": "55日突破",
    "pick": "综合精选", "rep": "重复出现"
};
function _slice(list){ return Array.prototype.slice.call(list); }
function _cnt(o){ return Object.keys(o).length; }
function _hasSel(){
    return sel.pick || sel.rep || (_cnt(sel.ex) + _cnt(sel.bd) + _cnt(sel.tb) + _cnt(sel.sig) + _cnt(sel.tags) > 0);
}
function _bar(html){
    var bar = document.getElementById("filterBar");
    if(html){
        bar.style.display = "flex";
        document.getElementById("filterTxt").innerHTML = html;
    } else {
        bar.style.display = "none";
    }
}
function _syncUI(){
    _slice(document.querySelectorAll(".card[data-f]")).forEach(function(c){
        var f = c.getAttribute("data-f"), on = false;
        if(f === "all"){ on = !((_cnt(sel.ex) + _cnt(sel.bd) + _cnt(sel.tb) + _cnt(sel.sig)) || sel.pick || sel.rep); }
        else if(f === "pick"){ on = sel.pick; }
        else if(f === "rep"){ on = sel.rep; }
        else { var p = f.split(":"); on = !!sel[p[0]][p[1]]; }
        if(on){ c.classList.add("card-on"); } else { c.classList.remove("card-on"); }
    });
    _slice(document.querySelectorAll(".tag-pick")).forEach(function(e){
        var t = e.getAttribute("data-tag");
        if(sel.tags[t]){ e.classList.add("tag-on"); } else { e.classList.remove("tag-on"); }
    });
}
function _kw(){
    var b = document.getElementById("kwBox");
    return b ? String(b.value || "").trim().toLowerCase() : "";
}
function clearKw(){
    var b = document.getElementById("kwBox");
    if(b){ b.value = ""; }
    applyFilter();
}
function _rowOK(t){
    var kw = _kw();
    if(kw){
        var code = String(t.getAttribute("data-code") || "").toLowerCase();
        var nm = String(t.getAttribute("data-name") || "").toLowerCase();
        var py = String(t.getAttribute("data-py") || "").toLowerCase();
        if(code.indexOf(kw) < 0 && nm.indexOf(kw) < 0 && py.indexOf(kw) < 0){ return false; }
    }
    var ex = t.getAttribute("data-ex");
    var tb = t.getAttribute("data-tb");
    var sig = t.getAttribute("data-sig");
    if(_cnt(sel.ex) && !sel.ex[ex]){ return false; }
    if(_cnt(sel.bd)){
        var bd = String(t.getAttribute("data-bd") || "");
        var bdOK = false;
        Object.keys(sel.bd).forEach(function(k){ if(bd.indexOf(k) >= 0){ bdOK = true; } });
        if(!bdOK){ return false; }
    }
    if(_cnt(sel.tb) && !sel.tb[tb]){ return false; }
    if(_cnt(sel.sig) && !sel.sig[sig]){ return false; }
    if(sel.pick && t.getAttribute("data-inpick") !== "1"){ return false; }
    if(sel.rep && !(parseInt(t.getAttribute("data-rep") || "0", 10) >= 2)){ return false; }
    var tk = Object.keys(sel.tags);
    if(!tk.length){ return true; }
    var named = tk.filter(function(k){ return k !== "__none__"; });
    var withNone = !!sel.tags["__none__"];
    var ts = (t.getAttribute("data-tags") || "").split("|").filter(function(x){ return x; });
    return (withNone && ts.length === 0) ||
           (named.length > 0 && ts.some(function(x){ return named.indexOf(x) >= 0; }));
}
function renumber(){
    var n = 0;
    _slice(document.querySelectorAll(".click-row")).forEach(function(t){
        if(t.style.display === "none"){ return; }
        var c = t.cells && t.cells[0];
        if(!c || !c.classList || !c.classList.contains("rn")){ return; }
        n++;
        c.textContent = n;
    });
}
/* ===== 历史命中检索：近 30 个交易日快照，跟着快速查找一起出结果 ===== */
var _histLastKw = null;
function _histTags(tg){
    if(!tg){ return "<span class='tag-none'>无匹配</span>"; }
    return String(tg).split("|").filter(function(x){ return x; }).map(function(x){
        var bad = x.indexOf("⚠") >= 0, good = x.indexOf("✔") >= 0;
        return "<span class='" + (bad ? "tag-bad" : (good ? "tag-good" : "tag-none")) + "'>" + esc(x) + "</span>";
    }).join(" ");
}
function _histDayGap(dstr, base){
    var a = Date.parse(dstr), b = Date.parse(base);
    if(isNaN(a) || isNaN(b)){ return null; }
    return Math.round((b - a) / 86400000);
}
function renderHist(){
    var wrap = document.getElementById("histWrap");
    if(!wrap){ return; }
    var kw = _kw();
    if(kw.length < 2 || !HIST || !HIST.rows || !HIST.rows.length){
        wrap.style.display = "none";
        wrap.innerHTML = "";
        _histLastKw = kw;
        return;
    }
    if(_histLastKw === kw){
        if(wrap.innerHTML){ wrap.style.display = "block"; return; }
    }
    _histLastKw = kw;

    var rows = HIST.rows, hit = [], i;
    for(i = 0; i < rows.length; i++){
        var r = rows[i];
        if(String(r.c || "").indexOf(kw) >= 0 || String(r.n || "").toLowerCase().indexOf(kw) >= 0
           || String(r.py || "").indexOf(kw) >= 0){
            hit.push(r);
        }
    }
    var todayCodes = [];
    _slice(document.querySelectorAll(".click-row")).forEach(function(t){
        var c = String(t.getAttribute("data-code") || "");
        var py = String(t.getAttribute("data-py") || "").toLowerCase();
        if(c && (c.indexOf(kw) >= 0 || py.indexOf(kw) >= 0)){ todayCodes.push(c); }
    });
    _HIST_HIT = hit;
    _HIST_KW = kw;

    var uniq = {};
    var bdc = {};
    hit.forEach(function(x){
        uniq[x.c] = 1;
        var b = String(x.b || "");
        var k = b.indexOf("科创") >= 0 ? "科创" : (b.indexOf("创业") >= 0 ? "创业"
              : (b.indexOf("北") >= 0 ? "北证" : (b.indexOf("深") >= 0 ? "深主板" : "沪主板")));
        bdc[k] = (bdc[k] || 0) + 1;
    });
    var bdStr = ["沪主板", "深主板", "创业", "科创", "北证"].filter(function(k){ return bdc[k]; })
        .map(function(k){ return k + " " + bdc[k]; }).join(" · ");
    var repN = 0;
    Object.keys(uniq).forEach(function(c){ if(_repTotal(c) >= 2){ repN++; } });
    var title = "<div class='hist-title'><b>历史命中</b><span class='cnt'>" + hit.length + " 条 · " +
        Object.keys(uniq).length + " 只</span>" +
        "<span style='font-size:11.5px;color:#8b7a4e'>近 " + (HIST.days || 0) + " 个交易日（" +
        (HIST.from || "—") + " ~ " + (HIST.to || "—") + "），不含今日</span>" +
        (bdStr ? "<span style='font-size:11.5px;color:#e2c67a'>" + bdStr + "</span>" : "") +
        (repN ? "<span style='font-size:11.5px;color:#ff9b85'>重复出现 " + repN + " 只</span>" : "") +
        "<span style='font-size:11.5px;color:#8b7a4e'>点任意一行看当日详情</span>" +
        (todayCodes.length ? "<span class='hist-flag'>今日也在列</span>"
                           : "<span class='hist-flag off'>今日未命中</span>") + "</div>";

    if(!hit.length){
        wrap.innerHTML = title + "<div class='hist-note'>这批历史快照里没有出现过「" + esc(kw) + "」。" +
            (todayCodes.length ? "今日名单里有它。" : "今日名单里也没有它。") + "</div>";
        wrap.style.display = "block";
        return;
    }

    var HEAD = "<div class='tbl-wrap'><table><thead><tr><th class='col-rn'>#</th><th>日期</th><th>距今</th>" +
        "<th>板块</th><th>代码</th><th>名称</th><th>当时收盘</th><th>当日涨幅</th><th>首仓价</th><th>首仓止损</th>" +
        "<th>换手%</th><th>市值(亿)</th><th>成交额(亿)</th><th>信号</th><th>标签</th><th>当时建议</th>" +
        "</tr></thead><tbody>";

    var maxShow = 200, cells = "", shown = 0;
    for(i = 0; i < hit.length && i < maxShow; i++){
        var h = hit[i];
        var gap = _histDayGap(h.d, DATA_DATE);
        cells += "<tr class='hist-row' data-hi='" + i + "' onclick='openHist(" + i + ")'>" +
            "<td class='rn'>" + (i + 1) + "</td><td>" + esc(h.d) + "</td><td>" +
            (gap === null ? "—" : (gap <= 0 ? "当日" : gap + " 天")) + "</td>" +
            "<td>" + esc(h.b) + "</td><td>" + esc(h.c) + "</td><td>" + esc(h.n) + _repBadge(h.c) + "</td>" +
            "<td>" + aiF(h.p) + "</td><td class='" + (h.pc > 0 ? "up" : (h.pc < 0 ? "dn" : "")) + "'>" + aiPctS(h.pc) + "</td>" +
            "<td class='price-buy'>" + aiF(h.p0) + "</td><td class='price-stop'>" + aiF(h.sp) + "</td>" +
            "<td>" + aiF(h.tor) + "</td><td>" + aiF(h.mv) + "</td><td>" + aiF(h.amt) + "</td>" +
            "<td><span class='signal-badge'>" + (h.sig === 2 ? "系统2突破(55日)" : "系统1突破(20日)") + "</span></td>" +
            "<td>" + _histTags(h.tg) + "</td>" +
            "<td class='" + (String(h.adv || "").indexOf("谨慎") >= 0 ? "advise-warn" : "advise-ok") + "'>" +
            esc(h.adv || "—") + "</td></tr>";
        shown++;
    }
    var tail = hit.length > maxShow
        ? "<div class='hist-note'>只列最近 " + maxShow + " 条（共 " + hit.length + " 条），再输入几位代码可缩小范围。</div>"
        : (shown ? "" : "<div class='hist-note'>没有可显示的历史行。</div>");
    wrap.innerHTML = title + HEAD + cells + "</tbody></table></div>" + tail;
    wrap.style.display = "block";
}

/* ===== 历史命中行：点开当日快照详情 ===== */
var _HIST_HIT = [], _HIST_KW = "", _HIST_CODE = "", _HIST_CUR = -1;
function _todayIdx(code){
    for(var i = 0; i < (rawData || []).length; i++){
        if(String(rawData[i].ts_code) === String(code)){ return i; }
    }
    return -1;
}
function _hmRow(k, v){
    return "<div class='hm-row'><div class='k'>" + esc(k) + "</div><div class='v'>" + v + "</div></div>";
}
function _hmSec(t){
    return "<div class='hm-sec'>" + esc(t) + "</div>";
}
function _hmCell(k, v){
    return "<div class='hm-cell'><span class='ck'>" + esc(k) + "</span><span class='cv'>" + v + "</span></div>";
}
function _hmGrid(pairs){
    var s = "<div class='hm-grid'>";
    for(var i = 0; i < pairs.length; i++){ s += _hmCell(pairs[i][0], pairs[i][1]); }
    return s + "</div>";
}
function _hmCode(b){
    return b === null || b === undefined ? "—" : Number(b).toLocaleString("zh-CN");
}
function _histDatesOf(code, keepDate){
    var out = [], seen = {};
    for(var i = 0; i < ((HIST.rows) || []).length; i++){
        var x = HIST.rows[i];
        if(String(x.c) !== String(code)){ continue; }
        if(seen[x.d]){ continue; }
        seen[x.d] = 1;
        out.push(String(x.d));
    }
    if(keepDate && !seen[keepDate]){ out.push(String(keepDate)); }
    out.sort();
    out.reverse();
    return out;
}
function openHist(i){
    var h = _HIST_HIT[i];
    if(!h){ return; }
    _HIST_CUR = i;
    _HIST_CODE = String(h.c || "");
    var m = document.getElementById("histModal"), b = document.getElementById("hmBody"),
        t = document.getElementById("hmTitle"), btn = document.getElementById("hmTodayBtn");
    if(!m || !b){ return; }
    var gap = _histDayGap(h.d, DATA_DATE);
    var rep = _repTotal(h.c);
    var sig = (h.sig === 2) ? "系统2突破（55日新高）" : "系统1突破（20日新高）";
    if(h.stx){ sig = h.stx; }
    var tags = _histTags(h.tg);
    var pcCls = (h.pc > 0 ? "up" : (h.pc < 0 ? "dn" : ""));
    var html = "";

    /* —— 基础 —— */
    html += _hmSec("基础");
    html += _hmRow("日期", esc(h.d) + "　<span style='color:#7d8fa6'>（距数据日 " +
        (gap === null ? "—" : gap + " 天") + "）</span>");
    html += _hmRow("标的", "<b style='color:#dbe9fb'>" + esc(h.n) + "</b>　<span style='color:#8fa6c4'>" +
        esc(h.c) + "　" + esc(h.b) + (h.ex ? "　" + esc(h.ex) : "") + "</span>" +
        (rep >= 2 ? _repBadge(h.c) : ""));
    html += _hmRow("信号", "<span class='signal-badge'>" + esc(sig) + "</span>");
    html += _hmRow("当日标签", "<div class='hm-tagline'>" + (tags || "<span class='tag-none'>无匹配</span>") + "</div>");
    html += _hmRow("当时建议", "<span class='" + (String(h.adv || "").indexOf("谨慎") >= 0 ? "advise-warn" : "advise-ok") +
        "'>" + esc(h.adv || "—") + "</span>");

    /* —— 当日价格与波动 —— */
    html += _hmSec("当日价格与波动");
    html += _hmGrid([
        ["收盘", "<b>" + aiF(h.p) + "</b> 元"],
        ["涨跌幅", "<span class='" + pcCls + "'>" + aiPctS(h.pc) + "</span>"],
        ["当日最高", aiF(h.hi)],
        ["ATR（真实波幅）", aiF(h.atr)],
        ["10 日新高", aiF(h.h10)],
        ["55 日新高", aiF(h.h55)],
        ["偏离 55 日高", aiPctS(h.out)]
    ]);

    /* —— 海龟四档建仓计划 —— */
    html += _hmSec("海龟四档建仓计划（当日口径）");
    html += _hmGrid([
        ["第一档 触发价", "<span class='price-buy'>" + aiF(h.p0) + "</span>"],
        ["第一档 股数", _hmCode(h.u0)],
        ["第二档 触发价", aiF(h.p1)],
        ["第二档 股数", _hmCode(h.u1)],
        ["第三档 触发价", aiF(h.p2)],
        ["第三档 股数", _hmCode(h.u2)],
        ["第四档 触发价", aiF(h.p3)],
        ["第四档 股数", _hmCode(h.u3)],
        ["加满累计股数", _hmCode(h.ss)],
        ["加满均价", aiF(h.avg)],
        ["成本合计", h.ct === null || h.ct === undefined ? "—" : _hmCode(h.ct) + " 元"],
        ["占用资金比", aiF(h.cp) + "%"],
        ["下次加仓触发", aiPctS(h.nt)]
    ]);

    /* —— 止损与离场线 —— */
    html += _hmSec("止损与离场线（当日口径）");
    html += _hmGrid([
        ["首仓止损", "<span class='price-stop'>" + aiF(h.sp) + "</span>"],
        ["全面止损", "<span class='price-stop'>" + aiF(h.fs) + "</span>"],
        ["10 日离场线", aiF(h.l10)],
        ["20 日离场线", aiF(h.l20)]
    ]);

    /* —— 量价与规模 —— */
    html += _hmSec("量价与规模");
    html += _hmGrid([
        ["换手率", aiF(h.tor) + "%"],
        ["5 日均换手", aiF(h.t5) + "%"],
        ["成交额", aiF(h.amt) + " 亿"],
        ["总市值", aiF(h.mv) + " 亿"],
        ["流通市值", aiF(h.fmv) + " 亿"]
    ]);

    /* —— 该股在历史窗口里的全部上榜日 —— */
    var ds = _histDatesOf(h.c, h.d);
    if(ds.length){
        html += _hmSec("该股历史上榜记录（近 " + (HIST.days || 0) + " 个交易日）");
        html += _hmRow("共 " + ds.length + " 次",
            "<div class='hm-tagline'>" + ds.map(function(d){
                return "<span class='" + (d === h.d ? "hm-dcur" : "hm-dpast") + "'>" + esc(d) + "</span>";
            }).join("") + "</div>");
    }

    b.innerHTML = html;
    var idx = _todayIdx(h.c);
    if(t){ t.innerHTML = "历史快照 · " + esc(h.d) + "　" + esc(h.n); }
    if(btn){
        btn.style.display = (idx >= 0) ? "inline-block" : "none";
        btn.setAttribute("data-idx", idx);
        btn.textContent = "看该股今日详情 →";
    }
    m.style.display = "flex";
    document.documentElement.style.overflow = "hidden";
}
function closeHist(){
    var m = document.getElementById("histModal");
    if(m){ m.style.display = "none"; }
    document.documentElement.style.overflow = "";
}
function histGoToday(){
    var btn = document.getElementById("hmTodayBtn");
    var idx = btn ? parseInt(btn.getAttribute("data-idx") || "-1", 10) : -1;
    closeHist();
    if(idx >= 0){ openDetail(idx); }
}
/* 跳到当天的历史存档看板，并自动定位到该股（那份存档里是完整 K 线 + 综合研判） */
function histOpenDay(){
    var h = _HIST_HIT[_HIST_CUR];
    if(!h){ return; }
    var base = (HIST && HIST.base) ? HIST.base : "";
    if(!base){ alert("没有找到历史存档路径，无法打开当日看板。"); return; }
    var url = base + String(h.d) + ".html#" + String(h.c);
    var w = window.open(url, "_blank");
    if(!w){ alert("浏览器拦截了新窗口，请允许弹出窗口后重试。"); }
}
/* 被 #代码 打开时（例如从更晚的看板点过来），自动展示该股详情 */
function _bootHash(){
    var code = String(location.hash || "").replace(/^#/, "");
    if(!/^[0-9]{6}$/.test(code)){ return; }
    var list = window.rawData || [];
    for(var i = 0; i < list.length; i++){
        if(String(list[i].ts_code) === code){
            if(typeof openDetail === "function"){ openDetail(i); }
            if(typeof switchTab === "function"){ switchTab("chart"); }
            setTimeout(function(){
                var dv = document.getElementById("detailView");
                if(dv && dv.scrollIntoView){ dv.scrollIntoView({block: "start"}); }
            }, 150);
            return;
        }
    }
}
window.addEventListener("hashchange", _bootHash);
setTimeout(_bootHash, 60);
document.addEventListener("keydown", function(e){
    if(e.key === "Escape" || e.keyCode === 27){
        var m = document.getElementById("histModal");
        if(m && m.style.display !== "none"){ closeHist(); }
    }
});

function applyFilter(){
    var blocks = _slice(document.querySelectorAll(".sec-block"));
    _slice(document.querySelectorAll(".click-row")).forEach(function(t){
        t.style.display = _rowOK(t) ? "" : "none";
    });
    blocks.forEach(function(b){
        var rows = _slice(b.querySelectorAll(".click-row"));
        if(!rows.length){ return; }
        var any = false;
        rows.forEach(function(t){ if(t.style.display !== "none"){ any = true; } });
        b.style.display = any ? "" : "none";
    });

    _syncUI();
    renumber();
    renderHist();

    var shown = 0;
    _slice(document.querySelectorAll(".click-row")).forEach(function(t){
        if(t.style.display !== "none"){ shown++; }
    });
    var kw = _kw();
    if(!_hasSel() && !kw){
        _bar("全部信号 <b>" + shown + "</b> 只　<span style='color:#6f8dac'>（点上方卡片或标签开始筛选；点「命中信号 · 全部」回到这里）</span>");
        return;
    }
    var parts = [];
    ["ex","bd","tb","sig"].forEach(function(k){
        Object.keys(sel[k]).forEach(function(v){ parts.push(FILTER_LABEL[k + ":" + v] || v); });
    });
    if(sel.pick){ parts.push("综合精选"); }
    if(sel.rep){ parts.push("重复出现"); }
    var tk = Object.keys(sel.tags);
    if(tk.length){
        parts.push("标签 " + tk.map(function(t){ return t === "__none__" ? "无匹配" : t; }).join(" 或 "));
    }
    if(kw){ parts.push("查找「" + esc(kw) + "」"); }
    _bar("当前筛选：<b>" + parts.join(" &amp; ") + "</b>　共 <b>" + shown + "</b> 只" +
         "　<span style='color:#6f8dac'>（可继续点其他卡片或标签叠加）</span>");
}
function filterSections(el){
    var f = el ? el.getAttribute("data-f") : "all";
    if(f === "all"){ clearFilter(); return; }
    if(f === "pick"){
        sel.pick = !sel.pick;
    } else if(f === "rep"){
        sel.rep = !sel.rep;
    } else {
        var p = f.split(":");
        if(sel[p[0]][p[1]]){ delete sel[p[0]][p[1]]; }
        else { sel[p[0]][p[1]] = true; }
    }
    applyFilter();
}
function filterTag(el){
    var t = el ? el.getAttribute("data-tag") : null;
    if(!t){ return; }
    if(sel.tags[t]){ delete sel.tags[t]; }
    else { sel.tags[t] = true; }
    applyFilter();
}
function clearFilter(){
    sel = {ex:{}, bd:{}, tb:{}, sig:{}, pick:false, rep:false, tags:{}};
    applyFilter();
}

/* ===== 筛选方案：存在本浏览器 localStorage，只记条件不记行情 ===== */
var SKEY = "turtle_filter_schemes_v1";
function _schemes(){
    try{ return JSON.parse(localStorage.getItem(SKEY) || "{}") || {}; }catch(e){ return {}; }
}
function _setSchemes(o){
    try{ localStorage.setItem(SKEY, JSON.stringify(o)); return true; }catch(e){ return false; }
}
function _schemeName(){
    var parts = [];
    ["ex","bd","tb","sig"].forEach(function(k){
        Object.keys(sel[k]).forEach(function(v){ parts.push(FILTER_LABEL[k + ":" + v] || v); });
    });
    if(sel.pick){ parts.push("综合精选"); }
    Object.keys(sel.tags).forEach(function(t){ parts.push(t === "__none__" ? "无匹配" : t); });
    return parts.join("+") || "全部";
}
function renderSchemeSel(){
    var s = document.getElementById("schemeSel");
    if(!s){ return; }
    var all = _schemes(), cur = s.value;
    var html = "<option value=''>（选择已保存方案）</option>";
    Object.keys(all).sort().forEach(function(k){
        html += "<option value='" + k + "'>" + k + "</option>";
    });
    s.innerHTML = html;
    if(cur && all[cur]){ s.value = cur; }
}
function saveScheme(){
    if(!_hasSel()){ alert("当前没有任何筛选条件，先点卡片或标签再保存。"); return; }
    var name = prompt("给这套筛选起个名字（同名会覆盖）：", _schemeName());
    if(!name){ return; }
    name = String(name).trim().slice(0, 40);
    if(!name){ return; }
    var all = _schemes();
    all[name] = {
        ex: Object.keys(sel.ex), bd: Object.keys(sel.bd),
        tb: Object.keys(sel.tb), sig: Object.keys(sel.sig),
        pick: !!sel.pick, rep: !!sel.rep, tags: Object.keys(sel.tags)
    };
    if(!_setSchemes(all)){ alert("浏览器不允许在本地存储数据，保存失败。"); return; }
    renderSchemeSel();
    var s = document.getElementById("schemeSel");
    if(s){ s.value = name; }
    _bar("已保存方案：<b>" + esc(name) + "</b>　<span style='color:#6f8dac'>（下次点下拉框即可加载）</span>");
}
function loadScheme(name){
    if(!name){ return; }
    var v = _schemes()[name];
    if(!v){ return; }
    sel = {ex:{}, bd:{}, tb:{}, sig:{}, pick:!!v.pick, rep:!!v.rep, tags:{}};
    (v.ex || []).forEach(function(x){ sel.ex[x] = true; });
    (v.bd || []).forEach(function(x){ sel.bd[x] = true; });
    (v.tb || []).forEach(function(x){ sel.tb[x] = true; });
    (v.sig || []).forEach(function(x){ sel.sig[x] = true; });
    (v.tags || []).forEach(function(x){ sel.tags[x] = true; });
    applyFilter();
}
function deleteScheme(){
    var s = document.getElementById("schemeSel");
    var name = s && s.value;
    if(!name){ alert("先在下拉框里选择要删除的方案。"); return; }
    if(!confirm("删除筛选方案「" + name + "」？")){ return; }
    var all = _schemes();
    delete all[name];
    _setSchemes(all);
    if(s){ s.value = ""; }
    renderSchemeSel();
    _bar("已删除方案：<b>" + esc(name) + "</b>");
}

/* ===== 登录 / 注册：手机号 + 6 位短信验证码 =====
   服务端 register_server.py（/api/send_code、/api/login）优先；
   服务没起就走本机模式，验证码在弹窗里直接显示，单机自用即可。 */
var REG_API = (location.protocol === "file:") ? "http://127.0.0.1:8787" : location.origin;
var AUTH_KEY = "turtle_auth_v1";            // 登录态
var AUTH_USERS = "turtle_auth_users_v1";    // 本机建过的号：phone -> {code,nick,created}
var AUTH_CODE = "turtle_auth_code_v1";      // 本机验证码：{phone,code,exp,sentAt}
var CODE_TTL = 300;                          // 验证码 5 分钟有效
var SEND_GAP = 60;                           // 同一号码 60 秒只能发一次
var _authTimer = null;

function _ls(k, d){
    try{ var v = localStorage.getItem(k); return v ? JSON.parse(v) : d; }catch(e){ return d; }
}
function _lsSet(k, v){ try{ localStorage.setItem(k, JSON.stringify(v)); return true; }catch(e){ return false; } }
function _nowSec(){ return Math.floor(new Date().getTime() / 1000); }
function _phoneOK(p){ return /^1[0-9]{10}$/.test(String(p || "")); }
function _maskPhone(p){
    p = String(p || "");
    return p.length === 11 ? (p.slice(0, 3) + "****" + p.slice(7)) : p;
}
function _regNow(){
    var t = new Date(), p = function(x){ return (String(x).length < 2 ? "0" : "") + x; };
    return t.getFullYear() + "-" + p(t.getMonth() + 1) + "-" + p(t.getDate()) + " "
         + p(t.getHours()) + ":" + p(t.getMinutes());
}
function _regLocalCode(){
    var t = new Date();
    var p = function(x){ return (String(x).length < 2 ? "0" : "") + x; };
    return "TB" + String(t.getFullYear()).slice(2) + p(t.getMonth() + 1) + p(t.getDate())
         + "-" + String(Math.floor(1000 + Math.random() * 9000));
}
function _api(path, body){
    var opt = body
        ? {method: "POST", headers: {"Content-Type": "application/json"}, body: JSON.stringify(body)}
        : {method: "GET"};
    return fetch(REG_API + path, opt).then(function(r){ return r.json(); });
}
function _regMsg(html){
    var e = document.getElementById("regMsg");
    if(e){ e.innerHTML = html; }
}
function _regStat(total, local){
    var e = document.getElementById("regStat");
    if(!e){ return; }
    e.innerHTML = local ? ("本机账号 <b>" + total + "</b> 人") : ("已注册 <b>" + total + "</b> 人");
}

/* ---------- 账号存储 ---------- */
function _authMe(){ return _ls(AUTH_KEY, null); }
function _authSet(o){ _lsSet(AUTH_KEY, o); }
function _authUsers(){ return _ls(AUTH_USERS, {}) || {}; }
function _authUsersSet(o){ _lsSet(AUTH_USERS, o); }
function _authLocalTotal(){ return Object.keys(_authUsers()).length; }
function _codeGen(){ return String(Math.floor(100000 + Math.random() * 900000)); }
function _codeSave(phone, code){
    _lsSet(AUTH_CODE, {phone: phone, code: code, exp: _nowSec() + CODE_TTL, sentAt: _nowSec()});
}
function _codeCheck(phone, code){
    var c = _ls(AUTH_CODE, null);
    if(!c || c.phone !== phone){ return "先点「获取验证码」"; }
    if((c.exp || 0) < _nowSec()){ return "验证码过期了，重新获取一个"; }
    if(String(c.code) !== String(code)){ return "验证码不对"; }
    return "";
}

/* ---------- 弹窗 ---------- */
function openAuth(){
    var m = document.getElementById("authMask");
    if(!m){ return; }
    m.style.display = "flex";
    var me = _authMe();
    var ph = document.getElementById("aPhone"), nk = document.getElementById("aNick");
    if(me && me.phone && ph && !ph.value){ ph.value = me.phone; }
    if(me && me.nick && nk && !nk.value){ nk.value = me.nick; }
    var t = document.getElementById("authTitle");
    if(t){ t.innerHTML = me ? "切换 / 重新登录" : "登录 / 注册"; }
    _tip(me ? "当前已登录 " + esc(me.code || "") + "，换号请重新验证" : "验证码 5 分钟内有效，同一号码 60 秒只能发一次");
    var cd = document.getElementById("aCode");
    if(cd){ cd.value = ""; }
    if(ph){ try{ ph.focus(); }catch(e){} }
}
function closeAuth(){
    var m = document.getElementById("authMask");
    if(!m){ return; }
    if(m.classList && m.classList.contains("gate")){ return; }
    m.style.display = "none";
}
/* ---------- 首屏登录门：没登录只见登录页 ---------- */
function _gateOn(){
    var m = document.getElementById("authMask");
    if(!m){ return; }
    m.classList.add("gate");
    m.style.display = "flex";
    var de = document.documentElement;
    if(de && de.style){ de.style.overflow = "hidden"; }
    _gateStart();
}
function _gateOff(){
    var m = document.getElementById("authMask");
    if(!m){ return; }
    m.classList.remove("gate");
    m.style.display = "none";
    var de2 = document.documentElement;
    if(de2 && de2.style){ de2.style.overflow = ""; }
}
function _tip(html){
    var e = document.getElementById("aTip");
    if(e){ e.innerHTML = html; }
}
function _countdown(sec){
    var b = document.getElementById("aSend");
    if(!b){ return; }
    if(_authTimer){ clearInterval(_authTimer); _authTimer = null; }
    if(!(typeof setInterval === "function")){ return; }
    if(sec <= 0){ b.disabled = false; b.innerHTML = "获取验证码"; return; }
    b.disabled = true;
    b.innerHTML = sec + " 秒后重发";
    _authTimer = setInterval(function(){
        sec = sec - 1;
        if(sec <= 0){
            clearInterval(_authTimer); _authTimer = null;
            b.disabled = false; b.innerHTML = "获取验证码";
        } else {
            b.innerHTML = sec + " 秒后重发";
        }
    }, 1000);
}

/* ---------- 发验证码 ---------- */
function sendCode(){
    var ph = document.getElementById("aPhone");
    var phone = ph ? String(ph.value || "").replace(/[^0-9]/g, "") : "";
    if(!_phoneOK(phone)){
        _tip("<span class='err'>手机号要 11 位，1 开头</span>");
        return;
    }
    var last = _ls(AUTH_CODE, null);
    if(last && last.phone === phone && last.sentAt && (_nowSec() - last.sentAt) < SEND_GAP){
        var wait = SEND_GAP - (_nowSec() - last.sentAt);
        _countdown(wait);
        _tip("刚发过，<b>" + wait + "</b> 秒后可以再来一次");
        return;
    }
    _tip("正在发送……");
    var hitServer = false;
    try{
        _api("/api/send_code", {phone: phone}).then(function(d){
            if(!d || !d.ok){
                _tip("<span class='err'>" + ((d && d.msg) || "发送失败") + "</span>");
                return;
            }
            if(d.code){
                _codeSave(phone, d.code);
                _tip("验证码：<span class='dev'>" + d.code + "</span>　<span style='color:#6f8dac'>"
                     + esc(d.msg || "演示模式") + "，5 分钟内有效</span>");
            } else {
                _tip("验证码已发到 " + _maskPhone(phone) + "，5 分钟内有效。");
            }
            _countdown(SEND_GAP);
        }).catch(function(){ _sendLocal(phone); });
        hitServer = true;
    }catch(e){
        hitServer = false;
    }
    if(!hitServer){ _sendLocal(phone); }
}
function _sendLocal(phone){
    var code = _codeGen();
    _codeSave(phone, code);
    _countdown(SEND_GAP);
    _tip("本机模式（注册服务没启动）：验证码 <span class='dev'>" + code
         + "</span>　<span style='color:#6f8dac'>5 分钟内有效，直接填进去就行</span>");
}

/* ---------- 校验并登录 ---------- */
function doAuth(){
    var ph = document.getElementById("aPhone");
    var cd = document.getElementById("aCode");
    var nk = document.getElementById("aNick");
    var phone = ph ? String(ph.value || "").replace(/[^0-9]/g, "") : "";
    var code = cd ? String(cd.value || "").replace(/[^0-9]/g, "") : "";
    var nick = nk ? String(nk.value || "").trim().slice(0, 12) : "";
    if(!_phoneOK(phone)){ _tip("<span class='err'>手机号要 11 位，1 开头</span>"); return; }
    if(code.length !== 6){ _tip("<span class='err'>验证码是 6 位数字</span>"); return; }
    var go = document.getElementById("aGo");
    if(go){ go.disabled = true; go.innerHTML = "验证中……"; }
    var done = function(){ if(go){ go.disabled = false; go.innerHTML = "登录 / 注册"; } };
    try{
        _api("/api/login", {phone: phone, code: code, nick: nick}).then(function(d){
            done();
            if(!d || !d.ok){
                _tip("<span class='err'>" + ((d && d.msg) || "验证失败") + "</span>");
                return;
            }
            _authSet({phone: phone, nick: d.nick || nick, code: d.code,
                      token: d.token || "", mode: "server", at: _regNow()});
            try{ localStorage.removeItem(AUTH_CODE); }catch(e){}
            _renderAuth();
            _regStat(d.total);
            _regMsg("<span class='ok'>" + (d.existing ? "已登录" : "注册成功") + "</span>　" + esc(d.code || ""));
            _tip("<span class='ok'>" + (d.existing ? "登录成功" : "注册成功") + "</span>　注册号 " + esc(d.code || ""));
            _afterAuth();
        }).catch(function(){ done(); _authLocal(phone, code, nick); });
    }catch(e){
        done();
        _authLocal(phone, code, nick);
    }
}
function _authLocal(phone, code, nick){
    var err = _codeCheck(phone, code);
    if(err){ _tip("<span class='err'>" + err + "</span>"); return; }
    var users = _authUsers(), u = users[phone], isNew = false;
    if(!u){
        u = {code: _regLocalCode(), nick: nick, created: _regNow()};
        users[phone] = u;
        _authUsersSet(users);
        isNew = true;
    } else if(nick && nick !== u.nick){
        u.nick = nick;
        _authUsersSet(users);
    }
    _authSet({phone: phone, nick: u.nick || "", code: u.code, token: "",
              mode: "local", at: _regNow()});
    try{ localStorage.removeItem(AUTH_CODE); }catch(e){}
    _renderAuth();
    _regStat(_authLocalTotal(), true);
    _regMsg("<span class='ok'>" + (isNew ? "注册成功" : "已登录") + "</span>　" + esc(u.code));
    _tip("<span class='ok'>" + (isNew ? "注册成功" : "登录成功") + "</span>　本机账号 " + esc(u.code));
    _afterAuth();
}
function doLogout(){
    if(!confirm("退出登录？")){ return; }
    try{ localStorage.removeItem(AUTH_KEY); }catch(e){}
    _renderAuth();
    _gateOn();
    _regMsg("已退出登录");
}

/* ---------- 顶栏渲染 ---------- */
function _renderAuth(){
    _planBadge();
    var me = _authMe();
    var av = document.getElementById("authAvatar"), nm = document.getElementById("authName");
    var sb = document.getElementById("authSub"), btn = document.getElementById("authBtn");
    var out = document.getElementById("authOut");
    if(me && me.phone){
        if(av){
            av.innerHTML = me.nick ? esc(me.nick.slice(0, 1)) : esc(String(me.phone).slice(-2));
            av.className = "auth-avatar on";
        }
        if(nm){ nm.innerHTML = esc(me.nick || _maskPhone(me.phone)); }
        if(sb){
            sb.innerHTML = esc(me.code || "—") + "　·　" + _maskPhone(me.phone) + "　·　"
                         + (me.mode === "server" ? "服务端账号" : "本机账号");
        }
        if(btn){ btn.innerHTML = "切换账号"; }
        if(out){ out.style.display = ""; }
    } else {
        if(av){ av.innerHTML = "未"; av.className = "auth-avatar"; }
        if(nm){ nm.innerHTML = "未登录"; }
        if(sb){ sb.innerHTML = "手机号 + 短信验证码登录，首次自动注册"; }
        if(btn){ btn.innerHTML = "登录 / 注册"; }
        if(out){ out.style.display = "none"; }
    }
}
function refreshRegStat(){
    try{
        _api("/api/stats?limit=0").then(function(d){
            if(d && d.ok){ _regStat(d.total); }
            else { _regOffline(); }
        }).catch(function(){ _regOffline(); });
    }catch(e){ _regOffline(); }
}
function _regOffline(){
    _regStat(_authLocalTotal(), true);
    var me = _authMe();
    if(me && me.code){
        _regMsg("<span style='color:#6f8dac'>本机模式：注册服务没启动，账号只存这台电脑</span>");
    } else {
        _regMsg("<span style='color:#6f8dac'>本机模式，注册服务没启动也能登录</span>");
    }
}

/* ===== 会员计费：套餐 → 订单 → 支付 → 激活 ===== */
var MEM_KEY = "turtle_member_v1";
var ORD_KEY = "turtle_order_v1";
var PLANS = __PLANS_JSON__;
var PAY_CFG = {
    qrWx: "data:image/png;base64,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OyfYVkAowCYAUF0RK2zB9w6Hw2g0JiQkyHOxiCgiAxRFPfrooyzLchy3ePFihmEEjgNj8LPPPrtw4QLDMP3797/ttttU8lCrq6tZliVJMjc3V8LmBEHccccda9asWbVqVV5e3oULF1iWpWm6oqKiV69excXFH374YYcOHQTjVx5iMX78eNj0e//99wOBgKSTa9euBYfG7bffftddd2lJlk1MTITpqq2tDQaDuPCQZBFEmwosqaurE96dhVQo+CDkEcjtNe7f0G4v8zz/m9/8pl+/fgRB/PDDD5999hmEuwJPVVdXL1myxGw2G43GSZMmqQjWEARx7do1CESFTTk5+vfvT1FUJBK5ePFibW1teXn51atXI5FIRkZG//79o2UEwENl8ODBgwcP5jhuz549K1asgE7CIX6/f9GiRdD0xIkTzWazenIB/FdiYmJWVhZErV29ehUlwJFkEW3OXcDzfFZWlnivBri1urpaL0aAE9pstunTp4OD8i9/+cuFCxcgEcBgMLz++utlZWUMw9x777333HMPx3GkMerKDIVC8MHlckUznMHoHjp0aHFx8UcffdSxY0fg0AZdqCaTafr06RaLxW63L1y4sLS01GQyMQxDkuRbb731888/cxw3cODA+++/X9EcjnZacZ4YAkkW0YY8BkAB7dq1E75kGAY45cqVKzzPe9weXdoyGo0cx91zzz1jxowJhUKXL19+7rnnaJqmKGr16tUff/wxZIW99NJLhn91K6qFmJCQAPYvGIaKTw6gv9zc3NGjR48ZMyY9PV2S1BvtwEgk0rdv38cffzwYDHq93ueee87n85nN5vXr1y9evNhut5tMptmzZ5tMJo05snyEhwcJOJFx1SHJItqKo4AgCL/fD85NUM8CK+/SpUuPPfbYfffdB6lKjkSH3J6NLw4JCG7u3LmdO3cmSfL7779/5ZVXtm/fPmvWLIqifD7f7JdnK0anSrrtcrmgq1euXNGiMQa7dtofPDzPz549+/bbb49EIrt27Zo5c+bevXtfeOEFkiTr6+unT5/eq1cvkAHTMsl13rry8nJwXzSmBgQCSRZx4+Hq1auhUMhgMHg8HoFfMjMzDx8+/PXXX5eVlQkCBZJof6/XG4c6KjgN0tLS5s+fDyKHH3/88bhx42ia9vl8DzzwwKTJk7SQV1JSEnDWhQsX1B0aQqCr9qcCTEJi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",            // 微信收款码：图片路径 / http 地址 / data:image/png;base64,...
    qrAli: "",           // 支付宝收款码：同上
    tip: "扫码支付后，备注订单号，点「我已支付」；确认到账后管理员发激活码。",
    offlineAuto: false   // 必须由管理员在后台确认到账后才开通，本机不自动放行
};
var _planSel = "";
var _orderState = null;

function _planObj(k){ return PLANS[k] || null; }
function _memberGet(){ return _ls(MEM_KEY, null); }
function _memberSet(o){ return _lsSet(MEM_KEY, o); }
function _memberOK(){
    var m = _memberGet();
    if(!m || !m.phone){ return false; }
    if(!m.expireAt){ return true; }
    return m.expireAt > _nowSec();
}
function _memberLeft(){
    var m = _memberGet();
    if(!m || !m.phone){ return -2; }
    if(!m.expireAt){ return -1; }
    return Math.max(0, Math.ceil((m.expireAt - _nowSec()) / 86400));
}
function _planLv(){
    /* 无门模式：付费门已关闭，全部功能默认开放 */
    return 4;
}
function _expTxt(sec){
    if(!sec){ return "永久"; }
    var d = new Date(sec * 1000), p = function(x){ return (String(x).length < 2 ? "0" : "") + x; };
    return d.getFullYear() + "-" + p(d.getMonth() + 1) + "-" + p(d.getDate());
}
function _planBadge(){
    var e = document.getElementById("planBadge");
    if(!e){ return; }
    var m = _memberGet(), left = _memberLeft();
    if(!m || !m.phone || !_memberOK()){ e.style.display = "none"; return; }
    e.style.display = "";
    e.className = "plan-badge" + (m.lv >= 4 ? " lv4" : (left >= 0 && left <= 7 ? " soon" : ""));
    e.innerHTML = esc(m.planName || "会员") + "　" + (left < 0 ? "永久" : (left + " 天"));
}
function pickPlan(el){
    var k = (el && el.getAttribute) ? el.getAttribute("data-plan") : String(el || "");
    var p = _planObj(k);
    if(!p){ return; }
    _planSel = k;
    var cards = document.querySelectorAll(".plan-card");
    for(var i = 0; i < cards.length; i++){
        cards[i].className = (cards[i].getAttribute("data-plan") === k) ? "plan-card on" : "plan-card";
    }
    var n = document.getElementById("planNote");
    if(n){
        n.innerHTML = "已选 <b>" + esc(p.name) + "</b>　" + esc(p.term) + "　¥" + esc(p.priceTxt)
                    + "，点「下一步」填手机号验证。";
    }
}
function stepTo(n){
    var ids = ["as1", "as2", "as3"], i, e;
    for(i = 0; i < 3; i++){
        e = document.getElementById(ids[i]);
        if(e){ e.className = "as" + (i + 1 === n ? " on" : (i + 1 < n ? " done" : "")); }
    }
    var sp = document.getElementById("stepPlan"), sa = document.getElementById("stepAcct"), sy = document.getElementById("stepPay");
    if(sp){ sp.style.display = (n === 1 ? "block" : "none"); }
    if(sa){ sa.style.display = (n === 2 ? "block" : "none"); }
    if(sy){ sy.style.display = (n === 3 ? "block" : "none"); }
    var t = document.getElementById("authTitle");
    if(t){ t.innerHTML = (n === 1 ? "选择套餐" : (n === 2 ? "手机号验证" : "支付与激活")); }
    if(n === 2){
        var ph = document.getElementById("aPhone");
        if(ph){ try{ ph.focus(); }catch(err){} }
    }
    if(n === 3){ _orderShow(); _pollStart(); }
}
function _orderNo(){
    var t = new Date(), p = function(x){ return (String(x).length < 2 ? "0" : "") + x; };
    return "HG" + String(t.getFullYear()).slice(2) + p(t.getMonth() + 1) + p(t.getDate())
         + p(t.getHours()) + p(t.getMinutes()) + String(Math.floor(10 + Math.random() * 89));
}
function _orderNew(phone, planKey){
    var p = _planObj(planKey) || PLANS["basic"];
    if(!_planObj(planKey)){ planKey = "basic"; }
    var old = _ls(ORD_KEY, null);
    if(old && old.phone === phone && old.plan === planKey && old.status !== "active"){
        _orderState = old;
    } else {
        var o = {order: _orderNo(), phone: phone, plan: planKey, planName: p.name,
                 amount: p.priceTxt, days: p.days, status: "pending", mode: "local", at: _regNow()};
        _lsSet(ORD_KEY, o);
        _orderState = o;
    }
    _orderShow();
    try{
        _api("/api/order", {phone: phone, plan: planKey}).then(function(d){
            if(d && d.ok && d.order){
                var o2 = _orderState || {};
                o2.order = d.order.no || o2.order;
                o2.amount = d.order.amountTxt || o2.amount;
                o2.mode = "server";
                o2.status = d.order.status || "pending";
                _lsSet(ORD_KEY, o2);
                _orderState = o2;
                _orderShow();
            }
        }).catch(function(){});
    }catch(e){}
}
function _orderShow(){
    var o = _orderState || _ls(ORD_KEY, null);
    if(!o){ return; }
    var set = function(id, v){ var e = document.getElementById(id); if(e){ e.innerHTML = v; } };
    set("payNo", esc(o.order || "—"));
    set("payPlan", esc(o.planName || "") + "　" + (o.days ? (o.days + " 天") : "永久"));
    set("payAmt", "¥" + esc(String(o.amount)));
    var st = {pending: "待支付", paying: "已提交，等待管理员核对", active: "已确认到账，正在开通"};
    set("payStat", st[o.status] || o.status || "待支付");
    _qrRender(o);
    var t = document.getElementById("payTip");
    if(t){
        t.innerHTML = (o.mode === "server") ? PAY_CFG.tip
            : "<span class='err'>未连上注册服务</span>：先运行 register_server.py，再用 http://127.0.0.1:8787 打开本页；否则付了款也没法核对、没法开通。";
    }
}
function _qrRender(o){
    var q = document.getElementById("payQr");
    if(!q){ return; }
    var it = "";
    if(PAY_CFG.qrWx){ it += "<div class='pay-qr-item'><b>微信支付</b><img src='" + PAY_CFG.qrWx + "' alt='微信收款码'></div>"; }
    if(PAY_CFG.qrAli){ it += "<div class='pay-qr-item'><b>支付宝</b><img src='" + PAY_CFG.qrAli + "' alt='支付宝收款码'></div>"; }
    if(it){
        q.innerHTML = "<div class='pay-qrs'>" + it + "</div>"
            + "<div class='pay-hint'>扫码支付 <b>¥" + esc(String(o.amount || "")) + "</b> 元，付款备注 <b>"
            + esc(o.order || "") + "</b>（不备注不好认账）</div>";
    } else {
        q.innerHTML = "<span>收款码待配置</span><em>管理员把微信 / 支付宝收款码填进 PAY_CFG.qrWx、qrAli 后，这里显示二维码</em>";
    }
}
function copyOrder(){
    var o = _orderState || _ls(ORD_KEY, null);
    var no = (o && o.order) || "";
    if(!no){ return; }
    var done = function(){
        var t = document.getElementById("payCopyTip");
        if(!t){ return; }
        t.textContent = "已复制 " + no;
        setTimeout(function(){ t.textContent = ""; }, 2600);
    };
    try{
        if(navigator.clipboard && navigator.clipboard.writeText){
            navigator.clipboard.writeText(no).then(done, function(){ _copyFallback(no, done); });
        } else { _copyFallback(no, done); }
    }catch(e){ _copyFallback(no, done); }
}
function _copyFallback(txt, cb){
    try{
        var ta = document.createElement("textarea");
        ta.value = txt;
        ta.style.position = "fixed";
        ta.style.left = "-9999px";
        document.body.appendChild(ta);
        ta.select();
        document.execCommand("copy");
        document.body.removeChild(ta);
        if(cb){ cb(); }
    }catch(e){}
}
function _payTip(html){
    var t = document.getElementById("payTip");
    if(t){ t.innerHTML = html; }
}
var _pollTimer = null;
function _pollStart(){
    if(_pollTimer){ return; }
    _pollTimer = setInterval(_pollTick, 5000);
    setTimeout(_pollTick, 800);
}
function _pollStop(){
    if(_pollTimer){ clearInterval(_pollTimer); _pollTimer = null; }
}
function _pollTick(){
    var o = _orderState || _ls(ORD_KEY, null);
    if(!o || !o.order){ _pollStop(); return; }
    if(o.status === "active" || o.status === "activated"){ _pollStop(); return; }
    _api("/api/order?no=" + encodeURIComponent(o.order)).then(function(d){
        if(!d || !d.ok || !d.order){ return; }
        var od = d.order;
        if(od.status === "activated"){ _pollStop(); return; }
        if(od.status === "active" && od.key){
            _pollStop();
            _payTip("<span class='ok'>管理员已确认到账</span>，正在开通……");
            _api("/api/activate", {phone: o.phone, key: od.key}).then(function(r){
                if(r && r.ok){
                    _grant(r.plan || od.plan || o.plan, r.days, o.order, "server");
                    _payTip("<span class='ok'>开通成功</span>　" + esc(r.planName || "")
                        + "　到期 " + _expTxt(_memberGet().expireAt));
                } else {
                    _payTip("<span class='err'>" + ((r && r.msg) || "自动开通失败") + "</span>，激活码：" + esc(od.key));
                }
            }).catch(function(){ _payTip("已出激活码，请手动填入：" + esc(od.key)); });
            return;
        }
        if(od.status === "paying"){
            _payTip("已提交付款，等管理员核对到账……本页每 5 秒自动检查，通过后直接进入。");
        }
    }).catch(function(){});
}
function markPaid(){
    var o = _orderState || _ls(ORD_KEY, null);
    if(!o){ _payTip("还没有订单"); return; }
    if(o.mode === "server"){
        try{
            _api("/api/order/pay", {order: o.order}).then(function(d){
                if(d && d.ok){
                    o.status = "paying";
                    _lsSet(ORD_KEY, o);
                    _orderState = o;
                    _orderShow();
                    _payTip("已提交，等管理员确认到账后把激活码发给你；收到激活码填在下面点「激活并进入看板」。");
                } else {
                    _payTip("<span class='err'>" + ((d && d.msg) || "提交失败") + "</span>");
                }
            }).catch(function(){ _payTip("<span class='err'>连不上注册服务，先按本机模式开通</span>"); });
        }catch(e){ _payTip("<span class='err'>提交失败</span>"); }
        return;
    }
    if(!PAY_CFG.offlineAuto){
        _payTip("<span class='err'>没有连上注册服务，订单核不到账。</span>请先运行 register_server.py，再用 http://127.0.0.1:8787 打开本页。");
        return;
    }
    _grant(o.plan, o.days, o.order, "local");
}
function _grant(planKey, days, orderNo, mode){
    var p = _planObj(planKey) || PLANS["basic"];
    var me = _authMe() || {};
    var old = _memberGet(), base = _nowSec();
    if(old && old.phone === me.phone && old.expireAt && old.expireAt > base){ base = old.expireAt; }
    var exp = (days > 0) ? (base + days * 86400) : 0;
    _memberSet({phone: me.phone || "", plan: planKey, planName: p.name, lv: p.lv,
                order: orderNo || "", amount: p.price, paidAt: _regNow(),
                expireAt: exp, mode: mode || "local", at: _regNow()});
    var o = _orderState || _ls(ORD_KEY, null);
    if(o){ o.status = "active"; _lsSet(ORD_KEY, o); _orderState = o; }
    _renderAuth();
    _applyPlan();
    _orderShow();
    _regMsg("会员已开通：" + p.name);
    _gateOff();
    return exp;
}
function doActivate(){
    var e = document.getElementById("aKey");
    var key = e ? String(e.value || "").toUpperCase().replace(/[^A-Z0-9-]/g, "") : "";
    if(!key){ _payTip("激活码没填"); return; }
    var me = _authMe() || {};
    try{
        _api("/api/activate", {phone: me.phone, key: key}).then(function(d){
            if(d && d.ok){
                var o = _orderState || _ls(ORD_KEY, null) || {};
                _grant(d.plan || o.plan || "basic", d.days, d.order || o.order, "server");
                _payTip("<span class='ok'>激活成功</span>　" + esc(d.planName || "") + "　到期 " + _expTxt(_memberGet().expireAt));
            } else {
                _payTip("<span class='err'>" + ((d && d.msg) || "激活码无效") + "</span>");
            }
        }).catch(function(){ _payTip("<span class='err'>连不上注册服务，无法激活</span>"); });
    }catch(err){
        _payTip("本机模式不校验激活码，点「我已支付」即可开通");
    }
}
function _applyPlan(){
    var lv = _planLv();
    var show = function(sel, on){
        var list = document.querySelectorAll(sel);
        for(var i = 0; i < list.length; i++){ list[i].style.display = on ? "" : "none"; }
    };
    show(".history-bar", lv >= 2);
    show("#repPanel", lv >= 3);
    var tb = document.getElementById("tabBtnAI");
    if(tb){ tb.style.display = lv >= 3 ? "" : "none"; }
    var rb = document.getElementById("regBtn");
    if(rb){ rb.style.display = lv >= 4 ? "" : "none"; }
    var rs = document.getElementById("regStat");
    if(rs){ rs.style.display = lv >= 4 ? "" : "none"; }
    if(lv < 3){
        var aiTab = document.getElementById("tabAI");
        if(aiTab && aiTab.style.display === "block"){ switchTab("info"); }
    }
    _planBadge();
}
function _afterAuth(){
    var me = _authMe();
    if(!me || !me.phone){ return; }
    var m = _memberGet();
    if(m && m.phone === me.phone && _memberOK()){ _gateOff(); _applyPlan(); return; }
    _orderNew(me.phone, _planSel || (m && m.plan) || "basic");
    stepTo(3);
}
function _gateStart(){
    var me = _authMe(), mem = _memberGet();
    if(me && me.phone && mem && mem.phone === me.phone && !_memberOK()){
        _orderNew(me.phone, mem.plan || "basic");
        stepTo(3);
        _payTip("会员已于 " + _expTxt(mem.expireAt) + " 到期，续费后继续使用。");
        return;
    }
    if(me && me.phone){ _orderNew(me.phone, _planSel || "basic"); stepTo(3); return; }
    stepTo(_planSel ? 2 : 1);
    _tip("验证码 5 分钟内有效，同一号码 60 秒只能发一次");
}

function initAuth(){
    /* 无门模式：不拦屏、不注册账号，直接进看板并放开全部功能 */
    var m = document.getElementById("authMask");
    if(m){ m.style.display = "none"; m.className = "auth-mask"; }
    var de = document.documentElement;
    if(de && de.style){ de.style.overflow = ""; }
    _applyPlan();
}

/* ---------- 注册人员名单 ---------- */
function toggleRegList(){
    var box = document.getElementById("regList");
    if(!box){ return; }
    var showing = (box.style.display === "" || box.style.display === "block");
    if(showing){ box.style.display = "none"; return; }
    box.style.display = "block";
    box.innerHTML = "<div style='padding:10px 14px;color:#8fa6c4;font-size:12px'>正在加载……</div>";
    var me = _authMe();
    try{
        _api("/api/stats?limit=200").then(function(d){
            if(!d || !d.ok){
                box.innerHTML = "<div style='padding:10px 14px;color:#ff6b6b'>" + ((d && d.need_admin) ? "该名单仅管理员可见，请到后台 /admin 登录" : "读取失败") + "</div>";
                return;
            }
            var rows = "";
            (d.list || []).forEach(function(it, i){
                rows += "<tr><td>" + (i + 1) + "</td><td><code>" + esc(it.code) + "</code></td><td>"
                      + (esc(it.nick) || "—") + "</td><td>" + esc(it.phone) + "</td><td>"
                      + esc(it.created) + "</td></tr>";
            });
            if(!rows){ rows = "<tr><td colspan='5' style='color:#7d93b0'>还没有人注册</td></tr>"; }
            box.innerHTML =
                "<table><thead><tr><th style='width:44px'>#</th><th>注册号</th><th>昵称</th>"
              + "<th>手机号</th><th>注册时间</th></tr></thead><tbody>" + rows + "</tbody></table>"
              + "<div style='padding:8px 14px;color:#6f8dac;font-size:12px'>共 " + d.total
              + " 人（今日新增 " + d.today + "）"
              + (me && me.code ? "　·　你是 <code>" + esc(me.code) + "</code>" : "")
              + "　·　完整名单：<code>" + esc(REG_API) + "/admin</code></div>";
        }).catch(function(){
            var users = _authUsers(), ks = Object.keys(users), rows = "";
            ks.forEach(function(ph, i){
                var u = users[ph] || {};
                rows += "<tr><td>" + (i + 1) + "</td><td><code>" + esc(u.code || "—") + "</code></td><td>"
                      + (esc(u.nick) || "—") + "</td><td>" + esc(_maskPhone(ph)) + "</td><td>"
                      + esc(u.created || "—") + "</td></tr>";
            });
            if(!rows){ rows = "<tr><td colspan='5' style='color:#7d93b0'>本机还没有账号</td></tr>"; }
            box.innerHTML =
                "<table><thead><tr><th style='width:44px'>#</th><th>注册号</th><th>昵称</th>"
              + "<th>手机号</th><th>建号时间</th></tr></thead><tbody>" + rows + "</tbody></table>"
              + "<div style='padding:8px 14px;color:#6f8dac;font-size:12px'>本机模式，只显示这台电脑上的账号；"
              + "运行 <code>D:/main/register_server.py</code> 后可汇总统计全部人员。</div>";
        });
    }catch(e){
        box.innerHTML = "<div style='padding:10px 14px;color:#ff6b6b'>读取失败</div>";
    }
}

function esc(s){
    return String(s == null ? "" : s).replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;");
}
function num(s){
    return esc(s).replace(/[↑↓]/g, "").trim();
}
function openDetail(idx){
    var d = rawData[idx];
    if(!d){return;}
    var f = d.fund || {};
    var rp = f.report ? "（" + f.report + "）" : "";
    document.getElementById("dvTitle").innerHTML =
        d.ts_code + "　" + d.name +
        "　<span style='font-size:13px;color:#8fa6c4'>" + (d.exchange||"") + " · " + d.board + "</span>";

    var prof = [
        ["交易所", (d.exchange||"") + " · " + d.board],
        ["现价", d.close.toFixed(2) + " 元"],
        ["当日涨幅", (d.pct_chg>0?"+":"") + d.pct_chg.toFixed(2) + "%"],
        ["当日最高", d.high_today.toFixed(2)],
        ["20日最高", d.h10.toFixed(2)],
        ["55日最高", d.h55.toFixed(2)],
        ["距55日高", (d.out_pct>0?"+":"") + d.out_pct.toFixed(2) + "%"],
        ["ATR(20)", d.atr.toFixed(3)],
        ["成交额", d.amount_yi.toFixed(2) + " 亿元"],
        ["当日换手率", d.turnover_rate.toFixed(2) + "%"],
        ["5日均换手", d.turn5_mean.toFixed(2) + "%"],
        ["总市值", d.total_mv.toFixed(2) + " 亿元"],
        ["流通市值", (d.float_mv || 0).toFixed(2) + " 亿元"],
        ["货币资金" + rp, (f.money != null) ? (f.money / 10000).toFixed(2) + " 亿元" : "—"],
        ["主营收入" + rp, (f.revenue != null) ? (f.revenue / 10000).toFixed(2) + " 亿元" : "—"],
        ["上市日期", f.list_date || "—"],
        ["公司全称", f.cname || "—"],
        ["突破信号", d.signal_text],
        ["口诀标签", renderTags(d.tags)],
        ["操作建议", d.advise]
    ];
    var ph = "";
    prof.forEach(function(kv){
        ph += "<div class='pf-item'><div class='pf-k'>" + kv[0] + "</div>" +
              "<div class='pf-v'>" + kv[1] + "</div></div>";
    });
    document.getElementById("profileBody").innerHTML = ph;

    var hs = f.holders || [];
    var hb = "";
    hs.forEach(function(h, i){
        hb += "<tr><td>" + (i+1) + "</td><td>" + esc(h.name) + "</td><td>" +
              num(h.shares) + "</td><td>" + num(h.pct) + "%</td><td>" + esc(h.kind) + "</td></tr>";
    });
    document.getElementById("holderBody").innerHTML =
        hb || "<tr><td colspan='5' class='empty'>暂无十大股东数据</td></tr>";

    var ih = [];
    if(f.intro){ ih.push(esc(f.intro)); }
    if(f.main){ ih.push("<b style='color:#8fa6c4'>主营业务：</b>" + esc(f.main)); }
    if(f.addr){ ih.push("<b style='color:#8fa6c4'>办公地址：</b>" + esc(f.addr)); }
    document.getElementById("dvIntro").innerHTML =
        ih.length ? ih.join("<br><br>") : "暂无公司简介（该股票未抓到 F10 资料）";

    var adviseCls = d.advise.indexOf("谨慎") >= 0 ? "advise-warn" : "advise-ok";
    var steps = [
        {tag: "① 首仓", p: d.p0, q: d.u0, st: d.stop_price},
        {tag: "② 第2档", p: d.p1, q: d.u1, st: d.p1 - 2*d.atr},
        {tag: "③ 第3档", p: d.p2, q: d.u2, st: d.p2 - 2*d.atr},
        {tag: "④ 加满", p: d.p3, q: d.u3, st: d.full_stop}
    ];
    var accQ = 0, accAmt = 0, html = "";
    steps.forEach(function(s, i){
        accQ += s.q;
        accAmt += s.p * s.q;
        var dist = (s.p - d.close) / d.close * 100;
        var distCls = dist >= 0 ? "dist-up" : "dist-dn";
        var head = "";
        if(i === 0){
            head = "<td rowspan='4'>" + d.board + "</td>" +
                   "<td rowspan='4'>" + d.ts_code + "</td>" +
                   "<td rowspan='4'>" + d.name + "</td>" +
                   "<td rowspan='4'>" + d.close.toFixed(2) + "</td>";
        }
        var tail = "";
        if(i === 0){
            tail = "<td rowspan='4'>" + d.avg_price.toFixed(2) + "</td>" +
                   "<td rowspan='4'>" + Math.round(d.cost_total).toLocaleString() + " 元</td>" +
                   "<td rowspan='4'>" + d.capital_pct.toFixed(1) + "%</td>" +
                   "<td rowspan='4' class='" + adviseCls + "'>" + d.advise + "</td>";
        }
        html += "<tr class='plan-row'>" + head +
            "<td class='step-tag'>" + s.tag + "</td>" +
            "<td class='step-price'>" + s.p.toFixed(2) + "</td>" +
            "<td class='" + distCls + "'>" + (dist >= 0 ? "+" : "") + dist.toFixed(2) + "%</td>" +
            "<td>" + s.q + "</td>" +
            "<td>" + Math.round(s.p * s.q).toLocaleString() + "</td>" +
            "<td>" + accQ + "</td>" +
            "<td>" + Math.round(accAmt).toLocaleString() + "</td>" +
            "<td class='price-stop'>" + s.st.toFixed(2) + "</td>" +
            tail + "</tr>";
    });
    document.getElementById("detailBody").innerHTML = html;

    CHART.d = d;
    CHART.hi = {S2: -1, S1: -1};
    redrawAll();
    AIrender(d);
    switchTab("info");
    document.getElementById("listView").style.display = "none";
    document.getElementById("detailView").style.display = "block";
    window.scrollTo(0,0);
}

function showList(){
    document.getElementById("detailView").style.display = "none";
    document.getElementById("listView").style.display = "block";
    window.scrollTo(0,0);
}

function switchTab(name){
    var isInfo = (name === "info");
    var isChart = (name === "chart");
    var isAI = (name === "ai");
    document.getElementById("tabInfo").style.display = isInfo ? "block" : "none";
    document.getElementById("tabChart").style.display = isChart ? "block" : "none";
    var aiEl = document.getElementById("tabAI");
    if(aiEl){ aiEl.style.display = isAI ? "block" : "none"; }
    document.getElementById("tabBtnInfo").className = "tab" + (isInfo ? " tab-on" : "");
    document.getElementById("tabBtnChart").className = "tab" + (isChart ? " tab-on" : "");
    var b3 = document.getElementById("tabBtnAI");
    if(b3){ b3.className = "tab" + (isAI ? " tab-on" : ""); }
}

/* ================= 第三界面：综合研判智能体（纯本地规则推理，不联网） ================= */
var AI = {d:null, ctx:null};

function aiLimit(d){
    var nm = String(d.name || ""), b = String(d.board || "");
    if(b.indexOf("北交所") >= 0){ return 30; }
    if(b.indexOf("科创") >= 0 || b.indexOf("创业") >= 0){ return 20; }
    if(nm.indexOf("ST") >= 0){ return 5; }
    return 10;
}
function aiMean(a){
    if(!a || !a.length){ return 0; }
    var s = 0;
    for(var i = 0; i < a.length; i++){ s += a[i]; }
    return s / a.length;
}
function aiMA(a, n){
    if(!a || !a.length){ return 0; }
    var k = Math.min(n, a.length), s = 0;
    for(var i = a.length - k; i < a.length; i++){ s += a[i]; }
    return s / k;
}
function aiF(x, p){
    if(x === null || x === undefined || !isFinite(x)){ return "—"; }
    return Number(x).toFixed(p === undefined ? 2 : p);
}
function aiPctS(x, p){
    if(x === null || x === undefined || !isFinite(x)){ return "—"; }
    return (x > 0 ? "+" : "") + Number(x).toFixed(p === undefined ? 2 : p) + "%";
}
function aiClamp(v){ return Math.max(0, Math.min(100, Math.round(v))); }
function aiBarCls(s){ return s >= 70 ? "g" : (s >= 50 ? "" : (s >= 35 ? "y" : "r")); }
function aiDimCls(s){ return s >= 70 ? "good" : (s >= 50 ? "" : (s >= 35 ? "warn" : "bad")); }

function aiBuild(d){
    var c = d.closes || [], h = d.highs || [], l = d.lows || [], v = d.vols || [];
    var n = c.length, f = d.fund || {};
    var close = n ? c[n - 1] : Number(d.close);
    var dims = [];

    /* ① 趋势结构（权重 25） */
    var m5 = aiMA(c, 5), m10 = aiMA(c, 10), m20 = aiMA(c, 20), m55 = aiMA(c, 55);
    var m20p = n >= 40 ? aiMean(c.slice(n - 40, n - 20)) : 0;
    var tS = 0, tNote = "";
    if(n < 60){
        tS = 45;
        tNote = "K 线样本仅 " + n + " 根（不足 60），均线结构无法完整判定，按中性 45 分计";
    }else{
        if(close > m5){ tS += 14; }
        if(m5 > m10){ tS += 14; }
        if(m10 > m20){ tS += 16; }
        if(m20 > m55){ tS += 18; }
        if(close > m55){ tS += 20; }
        if(m20p > 0 && m20 > m20p){ tS += 10; }else{ tS -= 6; }
        if(m5 > m10 && m10 > m20 && m20 > m55){
            tS += 8;
            tNote = "MA5 > MA10 > MA20 > MA55，完全多头排列，趋势结构完整";
        }else{
            tNote = "未形成完整多头排列（MA5 " + aiF(m5) + " / MA10 " + aiF(m10) + " / MA20 " + aiF(m20) + " / MA55 " + aiF(m55) + "）";
        }
        if(m20p > 0 && m20 <= m20p){ tNote += "；MA20 较 20 日前走平或下弯"; }
    }
    dims.push({name:"趋势结构", w:25, s:aiClamp(tS), note:tNote});

    /* ② 突破质量（权重 20） */
    var sS = (d.signal === 2) ? 30 : 18;
    var op = Number(d.out_pct);
    if(op >= -1 && op <= 3){ sS += 30; }
    else if(op > 3 && op <= 8){ sS += 18; }
    else if(op > 8){ sS += 6; }else{ sS += 10; }
    var vr = 0, vbase = 0;
    if(n >= 21){
        vbase = aiMean(v.slice(n - 21, n - 1));
        vr = vbase > 0 ? (v[n - 1] / vbase) : 0;
    }
    if(vr >= 1.5){ sS += 25; } else if(vr >= 1.0){ sS += 17; } else if(vr >= 0.7){ sS += 9; } else { sS += 4; }
    var pc = Number(d.pct_chg);
    var lim = aiLimit(d);
    if(pc >= 2 && pc <= 6){ sS += 15; }
    else if(pc > 6 && pc < lim * 0.85){ sS += 10; }
    else if(pc >= lim * 0.85 && pc < lim){ sS += 5; }
    else if(pc >= lim){ sS += 2; }
    else { sS += 3; }
    dims.push({name:"突破质量", w:20, s:aiClamp(sS),
        note:(d.signal === 2 ? "55 日新高突破" : "20 日新高突破（未创 55 日新高）") + "，距 55 日高点 " + aiPctS(d.out_pct) + "，突破日量能为 5 日均量的 " + aiF(vr, 2) + " 倍"});

    /* ③ 通道位置（权重 15） */
    var win = Math.min(55, n);
    var hi55 = 0, lo55 = 0;
    if(n >= 2 && win >= 2){
        hi55 = Math.max.apply(null, h.slice(n - win));
        lo55 = Math.min.apply(null, l.slice(n - win));
    }
    var rng = hi55 - lo55;
    var chanPos = rng > 0 ? (close - lo55) / rng : 0.5;
    var pS = 0;
    if(chanPos >= 0.90){ pS += 40; } else if(chanPos >= 0.75){ pS += 34; } else if(chanPos >= 0.50){ pS += 24; } else { pS += 10; }
    var upRoom = Number(d.l20_exit) > 0 ? (close / Number(d.l20_exit) - 1) * 100 : 0;
    if(upRoom >= 18){ pS += 30; } else if(upRoom >= 10){ pS += 24; } else if(upRoom >= 4){ pS += 14; } else { pS += 6; }
    var lpRoom = Number(d.l10_exit) > 0 ? (close / Number(d.l10_exit) - 1) * 100 : 0;
    if(lpRoom >= 8){ pS += 30; } else if(lpRoom >= 4){ pS += 20; } else { pS += 8; }
    dims.push({name:"通道位置", w:15, s:aiClamp(pS),
        note:"现价在 55 日通道 " + aiF(chanPos * 100, 0) + "% 分位（下沿 " + aiF(lo55) + " / 上沿 " + aiF(hi55) + "），距 20 日离场线 " + aiPctS(upRoom) + "，距 10 日最低 " + aiPctS(lpRoom)});

    /* ④ 量能换手（权重 15） */
    var vS = 0;
    var tr = Number(d.turnover_rate), t5 = Number(d.turn5_mean), amt = Number(d.amount_yi);
    var torRatio = t5 > 0 ? tr / t5 : 1;
    if(torRatio >= 1.5){ vS += 35; } else if(torRatio >= 1.2){ vS += 28; } else if(torRatio >= 0.9){ vS += 20; } else if(torRatio >= 0.7){ vS += 12; } else { vS += 6; }
    if(tr >= 2 && tr <= 12){ vS += 35; } else if(tr > 12 && tr <= 20){ vS += 26; } else if(tr > 20){ vS += 14; } else if(tr >= 1){ vS += 18; } else { vS += 8; }
    if(amt >= 5){ vS += 30; } else if(amt >= 2){ vS += 26; } else if(amt >= 1){ vS += 22; } else if(amt >= 0.5){ vS += 16; } else { vS += 10; }
    dims.push({name:"量能换手", w:15, s:aiClamp(vS),
        note:"当日换手 " + aiF(tr) + "%（5 日均换手 " + aiF(t5) + "%，为均值 " + aiF(torRatio, 2) + " 倍），成交额 " + aiF(amt) + " 亿元"});

    /* ⑤ 波动风险（权重 15，分数越高越可控） */
    var atrPct = close > 0 ? Number(d.atr) / close * 100 : 0;
    var rS = 0;
    if(atrPct <= 3){ rS += 40; } else if(atrPct <= 5){ rS += 33; } else if(atrPct <= 7){ rS += 24; } else if(atrPct <= 10){ rS += 13; } else { rS += 5; }
    var stopRoom = close > 0 ? (close - Number(d.stop_price)) / close * 100 : 0;
    if(stopRoom >= 6 && stopRoom <= 14){ rS += 30; } else if(stopRoom >= 3){ rS += 22; } else if(stopRoom > 14){ rS += 18; } else { rS += 8; }
    var dd20 = 0;
    if(n >= 20){
        var hi20 = Math.max.apply(null, c.slice(n - 20));
        dd20 = hi20 > 0 ? (hi20 - close) / hi20 * 100 : 0;
    }
    if(dd20 <= 4){ rS += 30; } else if(dd20 <= 8){ rS += 24; } else if(dd20 <= 14){ rS += 14; } else if(dd20 <= 20){ rS += 8; } else { rS += 4; }
    var badTags = [];
    (d.tags || []).forEach(function(t){
        var x = (t && t.t) ? t.t : String(t);
        if(x.indexOf("连续大涨") >= 0 || x.indexOf("短线急冲") >= 0){ rS -= 12; badTags.push(x); }
        if(x.indexOf("放量急跌") >= 0 || x.indexOf("阴跌走弱") >= 0){ rS -= 15; badTags.push(x); }
    });
    dims.push({name:"波动风险", w:15, s:aiClamp(rS),
        note:"ATR(20) " + aiF(d.atr, 3) + " 元，占价 " + aiF(atrPct) + "%；首仓止损低于现价 " + aiF(Math.abs(stopRoom)) + "%；近 20 日自高点回撤 " + aiF(dd20) + "%"});

    /* ⑥ 基本面体量（权重 10） */
    var qS = 0;
    var mv = Number(d.total_mv);
    if(mv >= 100){ qS += 40; } else if(mv >= 50){ qS += 34; } else if(mv >= 20){ qS += 26; } else if(mv >= 10){ qS += 18; } else if(mv >= 5){ qS += 12; } else { qS += 6; }
    var cashYi = (f.money !== null && f.money !== undefined) ? Number(f.money) / 10000 : null;
    var cashRatio = (cashYi !== null && mv > 0) ? cashYi / mv * 100 : null;
    if(cashRatio === null){ qS += 18; }
    else if(cashRatio >= 30){ qS += 30; } else if(cashRatio >= 15){ qS += 24; } else if(cashRatio >= 8){ qS += 18; } else if(cashRatio >= 3){ qS += 12; } else { qS += 8; }
    var revYi = (f.revenue !== null && f.revenue !== undefined) ? Number(f.revenue) / 10000 : null;
    if(revYi !== null){ qS += 20; } else { qS += 8; }
    var hSum = 0;
    (f.holders || []).forEach(function(x){
        var q = parseFloat(String(x.pct || "").replace(/[^0-9.]/g, ""));
        if(isFinite(q)){ hSum += q; }
    });
    if(hSum >= 50){ qS += 10; } else if(hSum > 0){ qS += 6; } else { qS += 4; }
    dims.push({name:"基本面体量", w:10, s:aiClamp(qS),
        note:"总市值 " + aiF(mv) + " 亿，货币资金 " + (cashYi !== null ? aiF(cashYi) + " 亿（占市值 " + aiF(cashRatio, 1) + "%）" : "未取到") + "，前十大合计 " + (hSum > 0 ? aiF(hSum, 1) + "%" : "未取到")});

    var total = 0;
    dims.forEach(function(x){ total += x.s * x.w / 100; });
    total = aiClamp(total);

    var verdict, vcls;
    if(total >= 80){ verdict = "结构完整 · 强"; vcls = "strong"; }
    else if(total >= 68){ verdict = "偏强 · 有短板"; vcls = "mid"; }
    else if(total >= 55){ verdict = "中性 · 需选择性"; vcls = "mid"; }
    else { verdict = "偏弱 · 高不确定"; vcls = "weak"; }

    var sorted = dims.slice().sort(function(a, b){ return b.s - a.s; });
    var best = sorted[0], worst = sorted[sorted.length - 1];
    var tail = "";
    if(worst.name === "趋势结构"){ tail = "均线结构尚未修复，这次突破带逆势反弹性质，先看结构能否走顺。"; }
    else if(worst.name === "突破质量"){ tail = "突破的幅度或量能配合偏弱，假突破概率高于常态。"; }
    else if(worst.name === "通道位置"){ tail = "价格在通道中的位置不占优，向上空间还没真正打开。"; }
    else if(worst.name === "量能换手"){ tail = "换手与成交额配合一般，突破缺少资金层面的验证。"; }
    else if(worst.name === "波动风险"){ tail = "波动偏大，2N 止损带容易被日内噪音扫到。"; }
    else { tail = "市值或现金厚度偏薄，抗冲击能力有限。"; }

    var say = "系统" + (d.signal === 2 ? "二（55 日）" : "一（20 日）") + "突破信号。现价 " + aiF(close) +
        " 元，处在 55 日通道 " + aiF(chanPos * 100, 0) + "% 分位。最强项 <em>" + best.name + "（" + best.s +
        "）</em>，最弱项 <em>" + worst.name + "（" + worst.s + "）</em>。" + tail +
        "现价距首仓触发价 " + (Number(d.p0) > 0 ? aiPctS((close / d.p0 - 1) * 100) : "—") + "，距 20 日离场线 " + aiPctS(upRoom) + "。";

    var risks = [];
    if(op > 8){ risks.push(["追高", "已高于 55 日高点 " + aiF(op) + "%，突破位回抽时成本明显偏高"]); }
    if(vr > 0 && vr < 1){ risks.push(["缩量", "突破日量能只有 5 日均量的 " + aiF(vr, 2) + " 倍，缺放量确认"]); }
    if(atrPct > 6){ risks.push(["波动", "ATR 占价 " + aiF(atrPct) + "%，2N 止损带宽约 " + aiF(2 * atrPct) + "%"]); }
    if(mv < 20){ risks.push(["体量", "总市值仅 " + aiF(mv) + " 亿，冲击成本与流动性折价偏高"]); }
    if(t5 < 1){ risks.push(["关注度", "5 日均换手 " + aiF(t5) + "%，换手偏低，进出不便"]); }
    if(pc >= lim - 1){ risks.push(["急涨", "当日涨幅 " + aiF(pc) + "%，已到 " + lim + "% 涨停附近，次日缺口与情绪回摆风险"]); }
    else if(pc >= lim * 0.85){ risks.push(["急涨", "当日涨幅 " + aiF(pc) + "%，单日涨幅偏大，短期情绪可能透支"]); }
    if(upRoom < 5){ risks.push(["贴线", "距 20 日离场线仅 " + aiF(upRoom) + "%，缓冲薄"]); }
    if(dd20 > 14){ risks.push(["回撤", "近 20 日自高点回撤 " + aiF(dd20) + "%，上行结构曾被破坏"]); }
    if(badTags.length){ risks.push(["标签", "命中风险标签：" + badTags.join("、")]); }
    if(String(d.exchange || d.board || "").indexOf("北交所") >= 0){ risks.push(["市场", "北交所标的，涨跌幅上限 " + lim + "%，流动性与主板口径不同"]); }

    var fails = [
        ["离场线", "若收盘跌破 20 日离场线 " + aiF(d.l20_exit) + " 元 → 系统二离场"],
        ["短离场", "若收盘跌破 10 日最低 " + aiF(d.l10_exit) + " 元 → 系统一离场"],
        ["假突破", "若突破后 5 个交易日内收盘回到 " + aiF(d.h55) + " 元之下 → 本次突破失败"],
        ["趋势", "若收盘价连续 3 日低于 MA20（当前 " + aiF(m20) + " 元）→ 结构转弱"]
    ];

    var plan = [
        ["首仓触发价", aiF(d.p0) + " 元", "被突破的前高"],
        ["首仓止损", aiF(d.stop_price) + " 元", "低于现价 " + aiF(Math.abs(stopRoom)) + "%"],
        ["第 2 档", aiF(d.p1) + " 元", "首仓 +0.5N"],
        ["第 3 档", aiF(d.p2) + " 元", "首仓 +1.0N"],
        ["加满档", aiF(d.p3) + " 元", "首仓 +1.5N"],
        ["加满止损", aiF(d.full_stop) + " 元", "第 4 档 −2N"],
        ["单档股数", String(d.u0), "每档 1 Unit"],
        ["加满占用", Math.round(d.cost_total).toLocaleString() + " 元", "占资金 " + aiF(d.capital_pct, 1) + "%"],
        ["加满均价", aiF(d.avg_price) + " 元", "四档等风险"],
        ["20 日离场线", aiF(d.l20_exit) + " 元", "现价高出 " + aiPctS(upRoom)],
        ["10 日离场线", aiF(d.l10_exit) + " 元", "现价高出 " + aiPctS(lpRoom)]
    ];

    return {d:d, close:close, n:n, dims:dims, total:total, verdict:verdict, vcls:vcls, say:say,
            risks:risks, fails:fails, plan:plan, best:best, worst:worst,
            m5:m5, m10:m10, m20:m20, m55:m55, m20p:m20p, vr:vr, vbase:vbase,
            chanPos:chanPos, hi55:hi55, lo55:lo55, upRoom:upRoom, lpRoom:lpRoom,
            tr:tr, t5:t5, amt:amt, torRatio:torRatio, atrPct:atrPct, stopRoom:stopRoom, dd20:dd20,
            cashYi:cashYi, cashRatio:cashRatio, revYi:revYi, hSum:hSum, mv:mv};
}

function AIrender(d){
    if(!d || !document.getElementById("aiDims")){ return; }
    AI.d = d;
    var ct = aiBuild(d);
    AI.ctx = ct;

    document.getElementById("aiScore").textContent = ct.total;
    var meta = document.getElementById("aiMeta");
    if(meta){
        meta.innerHTML = "研判口径：数据日期 " + (d.trade_date || "—") + "（收盘定盘）· 日线 " + ct.n + " 根" +
            ((d.dates && d.dates.length) ? "（" + d.dates[0] + " ~ " + d.dates[d.dates.length - 1] + "）" : "") +
            " · 新浪日 K 未复权 · ATR(20) 为 TR 简单均值 · 全部分数由本页字段现算，不含预测";
    }
    var bd = document.getElementById("aiBadge");
    bd.textContent = ct.verdict;
    bd.className = "ai-badge " + ct.vcls;
    document.getElementById("aiSay").innerHTML = ct.say;

    var dh = "";
    ct.dims.forEach(function(x){
        dh += "<div class='ai-dim'><div class='ai-dim-top'><span>" + x.name +
              "<span style='color:#5f7d9e;font-size:11px;margin-left:6px'>权重 " + x.w + "%</span></span><b>" +
              x.s + "</b></div><div class='ai-bar'><i class='" + aiBarCls(x.s) + "' style='width:" + x.s + "%'></i></div>" +
              "<div class='ai-dim-note'>" + x.note + "</div></div>";
    });
    document.getElementById("aiDims").innerHTML = dh;

    var ev = [
        ["均线", "MA5 " + aiF(ct.m5) + " / MA10 " + aiF(ct.m10) + " / MA20 " + aiF(ct.m20) + " / MA55 " + aiF(ct.m55) +
            "；MA20 较 20 日前 " + (ct.m20p > 0 ? aiPctS((ct.m20 / ct.m20p - 1) * 100) : "—"), aiDimCls(ct.dims[0].s)],
        ["突破", (d.signal === 2 ?
            "收盘 " + aiF(d.close) + " 元，高于 55 日高点 " + aiF(d.h55) + " 元 " + aiPctS(d.out_pct) :
            "收盘 " + aiF(d.close) + " 元，突破 20 日高点 " + aiF(d.h10) + " 元，距 55 日高点 " + aiF(d.h55) + " 元尚有 " + aiPctS(d.out_pct)), aiDimCls(ct.dims[1].s)],
        ["量能", "突破日量能 / 5 日均量 = " + aiF(ct.vr, 2) + " 倍；当日换手 " + aiF(ct.tr) + "%，成交额 " + aiF(ct.amt) + " 亿", aiDimCls(ct.dims[3].s)],
        ["通道", "55 日区间 " + aiF(ct.lo55) + " ~ " + aiF(ct.hi55) + "，现价 " + aiF(ct.chanPos * 100, 0) + "% 分位", aiDimCls(ct.dims[2].s)],
        ["ATR", "ATR(20) " + aiF(d.atr, 3) + " 元（占价 " + aiF(ct.atrPct) + "%），四档间距 0.5N ≈ " + aiF(0.5 * d.atr) + " 元", aiDimCls(ct.dims[4].s)],
        ["基本面", "市值 " + aiF(ct.mv) + " 亿 / 货币资金 " + (ct.cashYi !== null ? aiF(ct.cashYi) + " 亿" : "未取到") +
            " / 主营收入 " + (ct.revYi !== null ? aiF(ct.revYi) + " 亿" : "未取到"), aiDimCls(ct.dims[5].s)],
        ["样本", "日线 " + ct.n + " 根" + ((d.dates && d.dates.length) ? "（" + d.dates[0] + " ~ " + d.dates[d.dates.length - 1] + "）" : "") +
            "，来源新浪日 K，未标注复权", ""]
    ];
    var eh = "";
    ev.forEach(function(x){
        eh += "<div class='ai-li " + x[2] + "'><span class='k'>" + x[0] + "</span><span>" + x[1] + "</span></div>";
    });
    document.getElementById("aiEvid").innerHTML = eh;

    var rh = "";
    ct.risks.forEach(function(x){
        rh += "<div class='ai-li " + ((x[0] === "标签" || x[0] === "波动" || x[0] === "缩量") ? "bad" : "warn") +
              "'><span class='k'>" + x[0] + "</span><span>" + x[1] + "</span></div>";
    });
    if(!rh){
        rh = "<div class='ai-empty'>未触发硬性风险项（缩量突破 / 追高 / 高波动 / 小市值等），仍需关注大盘与板块联动。</div>";
    }
    if(ct.fails.length){ rh += "<div class='ai-sub-h'>失效条件 · 可判定</div>"; }
    ct.fails.forEach(function(x){
        rh += "<div class='ai-li bad'><span class='k'>" + x[0] + "</span><span>" + x[1] + "</span></div>";
    });
    document.getElementById("aiRisk").innerHTML = rh;

    var ph = "";
    ct.plan.forEach(function(x){
        ph += "<div><div class='kl'>" + x[0] + "</div><div class='vl'>" + x[1] + "</div>" +
              (x[2] ? "<div class='kl' style='margin-top:3px;color:#5f7d9e'>" + x[2] + "</div>" : "") + "</div>";
    });
    document.getElementById("aiPlan").innerHTML = ph;

    aiResetChat();
}

var AI_QUICK = [
    ["为什么是它", "why"],
    ["风险在哪", "risk"],
    ["怎么分批", "plan"],
    ["离场线怎么定", "exit"],
    ["同板块对比", "peer"],
    ["数据可信吗", "data"]
];

function aiPush(who, html){
    var log = document.getElementById("aiLog");
    if(!log){ return; }
    var el = document.createElement("div");
    el.className = "ai-msg " + who;
    el.innerHTML = html;
    log.appendChild(el);
    log.scrollTop = log.scrollHeight;
}

function aiResetChat(){
    var qbox = document.getElementById("aiQuick");
    if(qbox){
        qbox.innerHTML = "";
        AI_QUICK.forEach(function(x){
            var b = document.createElement("button");
            b.type = "button";
            b.className = "ai-qbtn";
            b.textContent = x[0];
            b.onclick = function(){ aiAskHit(x[1]); };
            qbox.appendChild(b);
        });
    }
    var log = document.getElementById("aiLog");
    if(log){ log.innerHTML = ""; }
    var ask = document.getElementById("aiAsk");
    if(ask){ ask.value = ""; }
    if(AI.d){
        aiPush("a", "已载入 <b>" + esc(AI.d.name || "") + "</b> 的看板数据（日线 " + (AI.ctx ? AI.ctx.n : 0) +
            " 根、通道、ATR、换手、基本面）。可以直接点上面的问题，或自己输入关键词。");
    }
}

function aiAskHit(key){
    var label = key;
    AI_QUICK.forEach(function(x){ if(x[1] === key){ label = x[0]; } });
    aiPush("u", esc(label));
    aiPush("a", aiAnswer(key));
}

function aiRoute(q){
    var s = String(q);
    if(/风险|危险|坑|雷|问题/.test(s)){ return "risk"; }
    if(/分批|加仓|仓位|几档|单位|建仓|unit|Unit/.test(s)){ return "plan"; }
    if(/离场|止损|出场|止盈|失效|退出/.test(s)){ return "exit"; }
    if(/能进|能不能进|值得|该买|可以买|能不能买|入场|上车/.test(s)){ return "buy"; }
    if(/板块|对比|同行|比一比|横向|排序/.test(s)){ return "peer"; }
    if(/股东|持股|机构|十大|主力/.test(s)){ return "hold"; }
    if(/市值|基本面|财务|现金|收入|主营|业绩|盈利/.test(s)){ return "fund"; }
    if(/数据|可信|口径|来源|复权|准不准|靠谱/.test(s)){ return "data"; }
    if(/为什么|凭什么|理由|优势|好在|入选/.test(s)){ return "why"; }
    return "help";
}

function aiSend(){
    var box = document.getElementById("aiAsk");
    if(!box){ return; }
    var q = box.value.trim();
    if(!q){ return; }
    aiPush("u", esc(q));
    box.value = "";
    aiPush("a", aiAnswer(aiRoute(q)));
}

function aiCopy(){
    var ct = AI.ctx, d = AI.d;
    if(!ct || !d){ return; }
    var L = [];
    L.push(d.ts_code + " " + d.name + "（" + (d.board || "") + "）　综合分 " + ct.total + " / 100　" + ct.verdict);
    L.push("数据日期 " + (d.trade_date || "—") + "　现价 " + aiF(d.close) + " 元　" + (d.signal === 2 ? "55 日突破" : "20 日突破"));
    ct.dims.forEach(function(x){ L.push("· " + x.name + " " + x.s + "：" + x.note); });
    L.push("风险：" + (ct.risks.length ? ct.risks.map(function(x){ return x[0] + "（" + x[1] + "）"; }).join("；") : "未触发硬性风险项"));
    L.push("失效：" + ct.fails.map(function(x){ return x[0] + "（" + x[1] + "）"; }).join("；"));
    L.push("纪律位：首仓 " + aiF(d.p0) + " / 止损 " + aiF(d.stop_price) + " / 加满 " + aiF(d.p3) + " / 加满止损 " + aiF(d.full_stop) + " / 离场线 " + aiF(d.l20_exit));
    L.push("以上由看板数据换算，仅供研究参考，不构成投资建议。");
    var txt = L.join(String.fromCharCode(10));
    function fallback(){
        try {
            var ta = document.createElement("textarea");
            ta.value = txt;
            document.body.appendChild(ta);
            ta.select();
            document.execCommand("copy");
            document.body.removeChild(ta);
        } catch(e) {}
    }
    function tip(ok){
        aiPush("a", ok ? "研判结论已复制到剪贴板，可直接粘贴到文档或聊天里。" : "复制被浏览器拦了，可以手动选中面板文字复制。");
    }
    try {
        if(navigator.clipboard && navigator.clipboard.writeText){
            navigator.clipboard.writeText(txt).then(function(){ tip(true); }, function(){ fallback(); tip(true); });
            return;
        }
    } catch(e) {}
    fallback();
    tip(true);
}

function aiAnswer(key){
    var d = AI.d;
    if(!d){ return "还没有载入股票数据，先在列表里点一只股票。"; }
    if(!AI.ctx){ AI.ctx = aiBuild(d); }
    var ct = AI.ctx;

    if(key === "buy"){
        var hard = ct.risks.length ? (ct.risks[0][0] + "：" + ct.risks[0][1]) : "本股未触发硬性风险项";
        return "买卖我不给指令，只把规则要求摆清楚：<br>· 现价 " + aiF(ct.close) + " 元相对首仓触发价 " + aiF(d.p0) + " 元为 " +
            aiPctS((ct.close / d.p0 - 1) * 100) + "；<br>· 按海龟口径要同时满足：收盘站稳 " + aiF(d.h55) +
            " 元以上、突破量能不低于 5 日均量、大盘与板块不同时处于急跌；<br>· 首仓止损 " + aiF(d.stop_price) +
            " 元（低于现价 " + aiF(Math.abs(ct.stopRoom)) + "%），单档 " + d.u0 + " 股，加满占用 " +
            Math.round(d.cost_total).toLocaleString() + " 元；<br>· 当前短板：" + ct.worst.name + " 只有 " + ct.worst.s +
            " 分；最大风险项：" + hard + "。";
    }
    if(key === "fund"){
        var ff = d.fund || {};
        return "体量与财务（" + (ff.report || "期次未取到") + "）：总市值 <b>" + aiF(d.total_mv) + "</b> 亿，流通市值 " +
            aiF(d.float_mv) + " 亿；货币资金 <b>" + (ct.cashYi !== null ? aiF(ct.cashYi) + " 亿（占市值 " + aiF(ct.cashRatio, 1) + "%）" : "未取到") +
            "</b>；主营收入 " + (ct.revYi !== null ? aiF(ct.revYi) + " 亿" : "未取到") + "。" +
            (ct.cashYi === null ? "<br>该股 F10 财务未抓到，体量只能按市值判断。" : "");
    }
    if(key === "hold"){
        var hs = (d.fund && d.fund.holders) || [];
        if(!hs.length){ return "十大股东数据未取到（该股 F10 页没有返回）。"; }
        var hl = "";
        hs.slice(0, 5).forEach(function(x, i){
            hl += "<br>· " + (i + 1) + "　" + esc(x.name) + "　" + num(x.pct) + "%　" + esc(x.kind);
        });
        return "前十大股东合计 " + aiF(ct.hSum, 1) + "%，前五名：" + hl +
            (ct.hSum >= 50 ? "<br>持股集中度较高，需留意大股东减持与质押公告。" : "");
    }
    if(key === "why"){
        var top = ct.dims.slice().sort(function(a, b){ return b.s - a.s; }).slice(0, 3);
        var lines = "";
        top.forEach(function(x){
            lines += "<br>· <b>" + x.name + " " + x.s + " 分</b>：" + x.note;
        });
        return "它进名单，是因为 " + (d.signal === 2 ? "当日最高价创 55 日新高（系统二信号）" : "当日最高价创 20 日新高（系统一信号）") +
            "，同时过了流动性门槛（5 日均换手 " + aiF(ct.t5) + "%，成交额 " + aiF(ct.amt) + " 亿）。得分最高的三项：" +
            lines + "<br>综合分 <b>" + ct.total + "</b>，评级「" + ct.verdict + "」。";
    }
    if(key === "risk"){
        if(!ct.risks.length){
            return "这次没有触发硬性风险项。仍要盯三件事：收盘跌破 20 日离场线 " + aiF(d.l20_exit) +
                " 元、成交量连续萎缩、以及大盘系统性回撤。";
        }
        var rl = "";
        ct.risks.forEach(function(x){ rl += "<br>· <b>" + x[0] + "</b>：" + x[1]; });
        return "本股触发 " + ct.risks.length + " 项风险：" + rl + "<br>可判定的失效条件见右侧面板（离场线 / 假突破 / MA20）。";
    }
    if(key === "plan"){
        return "看板既定规则换算（不是交易建议）：首仓触发价 <b>" + aiF(d.p0) + "</b> 元，首仓止损 <b>" + aiF(d.stop_price) +
            "</b> 元（−2N）；每上涨 0.5N（≈" + aiF(0.5 * d.atr) + " 元）加 1 个 Unit，依次 " + aiF(d.p1) + " / " + aiF(d.p2) +
            " / " + aiF(d.p3) + " 元；加满 4 个 Unit 共 " + d.sum_share + " 股，占用 " + Math.round(d.cost_total).toLocaleString() +
            " 元（占资金 " + aiF(d.capital_pct, 1) + "%），加满后整仓止损 <b>" + aiF(d.full_stop) + "</b> 元。" +
            "<br>提示：现价 " + aiF(ct.close) + " 元相对首仓价 " + aiPctS((ct.close / d.p0 - 1) * 100) +
            "，若已明显高于首仓价，等回抽到触发位附近再看，比直接追高更贴合规则。";
    }
    if(key === "exit"){
        return "两套离场口径：系统二看 20 日最低 <b>" + aiF(d.l20_exit) + "</b> 元（现价高出 " + aiF(ct.upRoom) +
            "%）；系统一看 10 日最低 <b>" + aiF(d.l10_exit) + "</b> 元（现价高出 " + aiF(ct.lpRoom) +
            "%）。再补一条假突破判据：突破后 5 个交易日内收盘回到 " + aiF(d.h55) + " 元之下，本次突破视为失败。";
    }
    if(key === "peer"){
        var peers = rawData.filter(function(x){ return x.board === d.board; });
        if(peers.length <= 1){ return "当前看板里 " + d.board + " 只有这一只信号，没有同板块样本可比。"; }
        var pTor = aiMean(peers.map(function(x){ return Number(x.turnover_rate) || 0; }));
        var pMv = aiMean(peers.map(function(x){ return Number(x.total_mv) || 0; }));
        var pAtr = aiMean(peers.map(function(x){ return Number(x.close) > 0 ? Number(x.atr) / Number(x.close) * 100 : 0; }));
        var rankT = 1;
        peers.forEach(function(x){ if((Number(x.turnover_rate) || 0) > ct.tr){ rankT++; } });
        return "同板块（" + d.board + "）今日共 " + peers.length + " 只突破信号。本股换手 " + aiF(ct.tr) + "% 排第 " +
            rankT + "（板块均值 " + aiF(pTor) + "%）；市值 " + aiF(ct.mv) + " 亿（均值 " + aiF(pMv) + " 亿）；ATR 占价 " +
            aiF(ct.atrPct) + "%（均值 " + aiF(pAtr) + "%）。" +
            (rankT <= Math.ceil(peers.length / 3) ? "资金关注度在板块内居前。" : "资金关注度在板块内偏中后。");
    }
    if(key === "data"){
        var d0 = (d.dates && d.dates.length) ? d.dates[0] : "—";
        var d1 = (d.dates && d.dates.length) ? d.dates[d.dates.length - 1] : (d.trade_date || "—");
        return "数据日期 <b>" + (d.trade_date || d1) + "</b>，日线样本 " + ct.n + " 根（" + d0 + " ~ " + d1 + "）。" +
            "<br>口径与限制：<br>· 复权：日 K 取自新浪行情接口，未标注前复权，若近期除权除息，55 日高点与长周期均线会失真；" +
            "<br>· ATR：近 20 日 TR 的简单均值，不是 Wilder 平滑，与原始海龟 2N 有细微差异；" +
            "<br>· 基本面：货币资金与主营收入来自新浪 F10 财报页" + (d.fund && d.fund.report ? "（" + d.fund.report + "）" : "") + "，存在披露滞后；" +
            "<br>· 未做：滑点与冲击成本、显著性检验、样本外验证。结论只能当研究参考。";
    }
    return "我只用本股在看板里的字段作答：均线、通道、ATR、换手、成交额、市值、货币资金、主营收入、股东、标签。可以点上面的问题按钮，或输入「风险」「分批」「离场」「板块」「数据」这类关键词。";
}

function sortCol(th, col){
    var table = th.closest("table");
    var tbody = table.tBodies[0];
    if(!tbody){return;}
    var rows = Array.prototype.slice.call(tbody.rows);
    var asc = (th.dataset.asc !== "1");
    Array.prototype.forEach.call(table.tHead.rows[0].cells, function(c){
        c.classList.remove("sorted");
        if(c !== th){ c.dataset.asc = ""; }
    });
    th.classList.add("sorted");
    th.dataset.asc = asc ? "1" : "0";
    rows.sort(function(a,b){
        var x = a.cells[col] ? a.cells[col].dataset.v : "";
        var y = b.cells[col] ? b.cells[col].dataset.v : "";
        var nx = parseFloat(x), ny = parseFloat(y);
        if(!isNaN(nx) && !isNaN(ny)){ return asc ? nx - ny : ny - nx; }
        return asc ? String(x).localeCompare(String(y)) : String(y).localeCompare(String(x));
    });
    rows.forEach(function(r){ tbody.appendChild(r); });
    renumber();
}

var CHART = {d:null, hi:{S2:-1, S1:-1}, zoom:1, buy:null};
var CHART_START = "2026-09-10";
var SYS_CFG = {
    "S2": {upN:55, dnN:20, upLab:"55日买入", dnLab:"20日离场"},
    "S1": {upN:20, dnN:10, upLab:"20日买入", dnLab:"10日离场"}
};
function viewWindow(d){
    var dates = d.dates || [];
    var len = dates.length;
    var cut = 0;
    for(var i=0;i<len;i++){
        if(String(dates[i]) >= CHART_START){ cut = i; break; }
    }
    if(!(cut > 0 && len - cut > 30)){ cut = 0; }
    var baseN = len - cut;
    var zoom = CHART.zoom || 1;
    var showN = Math.round(baseN / zoom);
    if(showN < 6){ showN = 6; }
    if(showN > baseN){ showN = baseN; }
    return {start: len - showN, n: showN};
}
function setZoom(z){
    CHART.zoom = z;
    _slice(document.querySelectorAll(".zoom-btn")).forEach(function(b){
        var v = Number(b.getAttribute("data-z"));
        if(v === z){ b.classList.add("zoom-on"); } else { b.classList.remove("zoom-on"); }
    });
    redrawAll();
}

// 通道：过去 n 根（不含当日）的最高 / 最低，海龟唐奇安通道口径
function rollMax(arr, n){
    var out = [];
    for(var i=0;i<arr.length;i++){
        if(i < n){ out.push(null); continue; }
        var mx = null;
        for(var j=i-n;j<i;j++){
            var v = arr[j];
            if(v === null || v === undefined || !isFinite(v)){ continue; }
            if(mx === null || v > mx){ mx = v; }
        }
        out.push(mx);
    }
    return out;
}
function rollMin(arr, n){
    var out = [];
    for(var i=0;i<arr.length;i++){
        if(i < n){ out.push(null); continue; }
        var mn = null;
        for(var j=i-n;j<i;j++){
            var v = arr[j];
            if(v === null || v === undefined || !isFinite(v)){ continue; }
            if(mn === null || v < mn){ mn = v; }
        }
        out.push(mn);
    }
    return out;
}
function lastNum(arr){
    for(var i=arr.length-1;i>=0;i--){
        if(arr[i] !== null && arr[i] !== undefined && isFinite(arr[i])){ return arr[i]; }
    }
    return null;
}
function redrawAll(){
    drawChart("S2", -1, null);
    drawChart("S1", -1, null);
    updateMetric();
}
function setBuy(v){
    var x = parseFloat(v);
    CHART.buy = (isFinite(x) && x > 0) ? x : null;
    redrawAll();
}
function updateMetric(){
    var d = CHART.d;
    if(!d){ return; }
    var closes = d.closes || [], highs = d.highs || [], lows = d.lows || [];
    if(!closes.length){
        ["metricS2", "metricS1"].forEach(function(id){
            var e = document.getElementById(id); if(e){ e.innerText = ""; }
        });
        return;
    }
    ["S2", "S1"].forEach(function(k){
        var el = document.getElementById(k === "S1" ? "metricS1" : "metricS2");
        if(!el){ return; }
        var cfg = SYS_CFG[k];
        var up = lastNum(rollMax(highs, cfg.upN));
        var dn = lastNum(rollMin(lows, cfg.dnN));
        if(up === null || dn === null){ el.innerText = ""; return; }
        var hiLast = highs[highs.length-1], clLast = closes[closes.length-1];
        var brk = (hiLast > up) ? "已突破" : ("差 " + ((up/hiLast-1)*100).toFixed(2) + "%");
        var hold = (clLast < dn) ? "已跌破" : ("上方 " + ((clLast/dn-1)*100).toFixed(2) + "%");
        var txt = "买入线 " + up.toFixed(2) + "（" + brk + "）　离场线 " + dn.toFixed(2) + "（" + hold + "）";
        if(CHART.buy){
            var du = (CHART.buy / up - 1) * 100;
            var dd = (CHART.buy / dn - 1) * 100;
            txt = "买入 " + CHART.buy.toFixed(2) + "　距买入线 " + (du >= 0 ? "+" : "") + du.toFixed(2) + "%　距离场线 " + (dd >= 0 ? "+" : "") + dd.toFixed(2) + "%";
        }
        el.innerText = txt;
    });
}

function roundRect(ctx, x, y, w, h, r){
    ctx.beginPath();
    ctx.moveTo(x+r, y);
    ctx.arcTo(x+w, y, x+w, y+h, r);
    ctx.arcTo(x+w, y+h, x, y+h, r);
    ctx.arcTo(x, y+h, x, y, r);
    ctx.arcTo(x, y, x+w, y, r);
    ctx.closePath();
}

function maOf(arr, n){
    var out = [], s = 0;
    for(var i=0;i<arr.length;i++){
        s += arr[i];
        if(i >= n){ s -= arr[i-n]; }
        out.push(i >= n-1 ? s/n : null);
    }
    return out;
}

function fx(v){ return (v === undefined || v === null) ? "—" : Number(v).toFixed(2); }

function drawChart(which, hoverIdx, mouseY){
    var d = CHART.d;
    if(!d){ return; }
    var isS1 = (which === "S1");
    var cv = document.getElementById(isS1 ? "cvS1" : "cvS2");
    if(!cv){ return; }
    var ctx = cv.getContext("2d");
    var W = cv.width, H = cv.height;
    var cfg = SYS_CFG[isS1 ? "S1" : "S2"];
    if(hoverIdx === undefined){ hoverIdx = CHART.hi[which]; }
    CHART.hi[which] = hoverIdx;

    ctx.clearRect(0,0,W,H);
    var bg = ctx.createLinearGradient(0,0,0,H);
    bg.addColorStop(0,"#0e1a2b"); bg.addColorStop(.55,"#0a1320"); bg.addColorStop(1,"#080f18");
    ctx.fillStyle = bg; ctx.fillRect(0,0,W,H);

    var closes = d.closes || [], dates = d.dates || [];
    var opens = d.opens || [], highs = d.highs || [], lows = d.lows || [], vols = d.vols || [];
    if(!closes.length){
        document.getElementById("barCount").innerText = 0;
        ctx.fillStyle = "#9fb6d4"; ctx.font = "15px system-ui,sans-serif";
        ctx.textAlign = "left";
        ctx.fillText("该股票未取到长周期K线数据（接口返回为空）", 40, 60);
        return;
    }
    var n = closes.length;
    // 唐奇安通道（完整历史先算，再随视野切片）
    var upFull = rollMax(highs, cfg.upN);
    var dnFull = rollMin(lows, cfg.dnN);

    var L = 66, R = W - 92;
    var T = 62, B = H - 158;
    var VT = B + 24, VB = H - 54;

    var series = [
        {arr: maOf(closes,360), color:"#ff7777", w:1.6},
        {arr: maOf(closes,55),  color:"#60e080", w:1.6},
        {arr: maOf(closes,20),  color:"#c77dff", w:1.6},
        {arr: maOf(closes,10),  color:"#6ec1ff", w:1.6},
        {arr: maOf(closes,5),   color:"#ffd166", w:1.4}
    ];

    // 视野：CHART_START 起，再按放大倍率截取最近一段（均线仍用完整历史计算）
    var vw = viewWindow(d);
    if(vw.start > 0){
        dates = dates.slice(vw.start); closes = closes.slice(vw.start);
        opens = opens.slice(vw.start); highs = highs.slice(vw.start);
        lows = lows.slice(vw.start); vols = vols.slice(vw.start);
        series.forEach(function(s){ s.arr = s.arr.slice(vw.start); });
        upFull = upFull.slice(vw.start); dnFull = dnFull.slice(vw.start);
        n = closes.length;
    }

    document.getElementById("barCount").innerText = n;
    var bw = Math.max(1.6, (R-L)/n * 0.72);

    var vmin = 1e18, vmax = -1e18;
    for(var i=0;i<n;i++){
        var hh0 = highs[i] || closes[i], ll0 = lows[i] || closes[i];
        if(hh0 > vmax){ vmax = hh0; }
        if(ll0 < vmin){ vmin = ll0; }
    }
    series.forEach(function(s){
        for(var j=0;j<s.arr.length;j++){
            var v = s.arr[j];
            if(v !== null && isFinite(v)){ if(v<vmin){vmin=v;} if(v>vmax){vmax=v;} }
        }
    });
    [upFull, dnFull].forEach(function(a){
        for(var j=0;j<a.length;j++){
            var v2 = a[j];
            if(v2 !== null && isFinite(v2)){ if(v2<vmin){vmin=v2;} if(v2>vmax){vmax=v2;} }
        }
    });
    if(CHART.buy && isFinite(CHART.buy)){
        if(CHART.buy < vmin){ vmin = CHART.buy; }
        if(CHART.buy > vmax){ vmax = CHART.buy; }
    }
    if(vmax <= vmin){ vmax = vmin + 1; }
    var pad = (vmax-vmin) * 0.06;
    vmin -= pad; vmax += pad;

    function X(i){ return n <= 1 ? L : L + (R-L) * i/(n-1); }
    function Y(v){ return B - (B-T) * ((v-vmin)/(vmax-vmin)); }

    ctx.lineWidth = 1;
    ctx.font = "11px system-ui,sans-serif";
    ctx.textAlign = "right";
    for(var g=0; g<=4; g++){
        var yy = T + (B-T)*g/4;
        ctx.strokeStyle = (g===4) ? "#2b4a6b" : "#17273c";
        ctx.beginPath(); ctx.moveTo(L, yy); ctx.lineTo(R, yy); ctx.stroke();
        ctx.fillStyle = "#7f97b6";
        ctx.fillText((vmax - (vmax-vmin)*g/4).toFixed(2), L-10, yy+4);
    }
    ctx.strokeStyle = "#131f30";
    var stepX = Math.max(24, Math.floor(n/8));
    for(var gx=0; gx<n; gx+=stepX){
        var pxx = X(gx);
        ctx.beginPath(); ctx.moveTo(pxx, T); ctx.lineTo(pxx, B); ctx.stroke();
    }

    ctx.strokeStyle = "#17273c";
    ctx.beginPath(); ctx.moveTo(L, VB); ctx.lineTo(R, VB); ctx.stroke();

    var volMax = 0;
    for(var i=0;i<vols.length;i++){ if(vols[i] > volMax){ volMax = vols[i]; } }
    if(volMax > 0){
        for(var i=0;i<n;i++){
            var vv = vols[i] || 0;
            var bh = (VB - VT) * (vv/volMax);
            if(bh < 0.5){ continue; }
            var upv = (opens[i] === undefined) ? (i>0 && closes[i] >= closes[i-1]) : (closes[i] >= opens[i]);
            var bx0 = X(i);
            ctx.fillStyle = upv ? "rgba(255,92,92,.40)" : "rgba(34,197,94,.40)";
            ctx.fillRect(bx0-bw/2, VB-bh, bw, bh);
        }
        ctx.fillStyle = "#5e7899"; ctx.textAlign = "right"; ctx.font = "10px system-ui,sans-serif";
        ctx.fillText(volMax.toFixed(1) + " 万手", R, VB + 15);
    }

    for(var i=0;i<n;i++){
        if(opens[i] === undefined){ continue; }
        var o = opens[i], c = closes[i], hi1 = highs[i] || c, lo1 = lows[i] || c;
        var x = X(i);
        var up = (c >= o);
        var col = up ? "#ff5c5c" : "#22c55e";
        ctx.strokeStyle = col; ctx.lineWidth = 1;
        ctx.beginPath(); ctx.moveTo(x, Y(hi1)); ctx.lineTo(x, Y(lo1)); ctx.stroke();
        var yo = Y(o), yc = Y(c);
        var top = Math.min(yo, yc), bh2 = Math.max(1.3, Math.abs(yc - yo));
        ctx.fillStyle = col;
        ctx.fillRect(x - bw/2, top, bw, bh2);
    }

    series.forEach(function(s){
        ctx.strokeStyle = s.color; ctx.lineWidth = s.w;
        ctx.shadowColor = s.color; ctx.shadowBlur = 5;
        ctx.beginPath();
        var started = false;
        for(var i=0;i<s.arr.length;i++){
            var v = s.arr[i];
            if(v === null || !isFinite(v)){ started = false; continue; }
            var px = X(i), py = Y(v);
            if(!started){ ctx.moveTo(px, py); started = true; }
            else { ctx.lineTo(px, py); }
        }
        ctx.stroke();
        ctx.shadowBlur = 0; ctx.shadowColor = "transparent";
    });

    // 唐奇安通道：上轨（突破开多）/ 下轨（跌破离场）
    function strokeChan(arr, color, lw){
        ctx.strokeStyle = color; ctx.lineWidth = lw;
        ctx.beginPath();
        var started = false;
        for(var i=0;i<arr.length;i++){
            var v = arr[i];
            if(v === null || v === undefined || !isFinite(v)){ started = false; continue; }
            var px = X(i), py = Y(v);
            if(!started){ ctx.moveTo(px, py); started = true; }
            else { ctx.lineTo(px, py); }
        }
        ctx.stroke();
    }
    strokeChan(upFull, "rgba(52,211,153,.95)", 2.2);
    strokeChan(dnFull, "rgba(248,113,113,.95)", 2.2);

    var upCur = lastNum(upFull), dnCur = lastNum(dnFull);
    ctx.font = "10px system-ui,sans-serif";
    if(upCur !== null){
        var yu = Y(upCur);
        if(yu > T && yu < B){
            ctx.fillStyle = "rgba(52,211,153,.85)"; ctx.textAlign = "left";
            ctx.fillText(cfg.upLab + " " + upCur.toFixed(2), L + 6, yu - 4);
        }
    }
    if(dnCur !== null){
        var yd = Y(dnCur);
        if(yd > T && yd < B){
            ctx.fillStyle = "rgba(248,113,113,.85)"; ctx.textAlign = "left";
            ctx.fillText(cfg.dnLab + " " + dnCur.toFixed(2), L + 6, yd + 14);
        }
    }

    // 我的买入价
    if(CHART.buy && isFinite(CHART.buy)){
        var yb = Y(CHART.buy);
        if(yb > T - 2 && yb < B + 2){
            ctx.setLineDash([8,5]); ctx.strokeStyle = "rgba(255,209,102,.88)"; ctx.lineWidth = 1.5;
            ctx.beginPath(); ctx.moveTo(L, yb); ctx.lineTo(R, yb); ctx.stroke();
            ctx.setLineDash([]);
        }
    }

    var lastY = Y(closes[n-1]);
    ctx.setLineDash([3,4]); ctx.strokeStyle = "rgba(230,237,247,.26)"; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(L, lastY); ctx.lineTo(R, lastY); ctx.stroke();
    ctx.setLineDash([]);

    // 右侧价格标记：最新价 + 五条均线当前值
    var MA_NAMES = ["MA360", "MA55", "MA20", "MA10", "MA5"];
    var tags = [];
    series.forEach(function(s, si){
        var lv = null;
        for(var i=s.arr.length-1;i>=0;i--){
            if(s.arr[i] !== null && isFinite(s.arr[i])){ lv = s.arr[i]; break; }
        }
        if(lv !== null){
            tags.push({y: Y(lv), oy: Y(lv), color: s.color, text: MA_NAMES[si] + " " + lv.toFixed(2), solid: false});
        }
    });
    var lastCol = (closes[n-1] >= (opens[n-1] || closes[n-1])) ? "#ff5c5c" : "#22c55e";
    tags.push({y: lastY, oy: lastY, color: lastCol, text: closes[n-1].toFixed(2), solid: true});
    if(upCur !== null){
        tags.push({y: Y(upCur), oy: Y(upCur), color: "#34d399", text: cfg.upLab + " " + upCur.toFixed(2), solid: false});
    }
    if(dnCur !== null){
        tags.push({y: Y(dnCur), oy: Y(dnCur), color: "#f87171", text: cfg.dnLab + " " + dnCur.toFixed(2), solid: false});
    }
    if(CHART.buy && isFinite(CHART.buy)){
        tags.push({y: Y(CHART.buy), oy: Y(CHART.buy), color: "#ffd166", text: "买入价 " + CHART.buy.toFixed(2), solid: true});
    }

    tags.sort(function(a, b){ return a.y - b.y; });
    var gap = 15;
    for(var ti=1;ti<tags.length;ti++){
        if(tags[ti].y - tags[ti-1].y < gap){ tags[ti].y = tags[ti-1].y + gap; }
    }
    if(tags.length){
        if(tags[tags.length-1].y > B + 2){ tags[tags.length-1].y = B + 2; }
        for(var ti=tags.length-2;ti>=0;ti--){
            if(tags[ti+1].y - tags[ti].y < gap){ tags[ti].y = tags[ti+1].y - gap; }
        }
        if(tags[0].y < T - 2){ tags[0].y = T - 2; }
    }

    ctx.font = "9.5px system-ui,sans-serif";
    tags.forEach(function(t){
        if(!t.solid){
            ctx.fillStyle = t.color;
            ctx.beginPath();
            ctx.arc(R, t.oy, 2.2, 0, Math.PI * 2);
            ctx.fill();
        }
        var x0 = R + 5;
        var maxW = W - 4 - x0;
        var bw3 = Math.min(ctx.measureText(t.text).width + 11, maxW);
        var y0 = t.y - 7.5;
        ctx.fillStyle = t.solid ? t.color : "rgba(9,18,30,.92)";
        ctx.fillRect(x0, y0, bw3, 15);
        if(!t.solid){
            ctx.strokeStyle = t.color; ctx.lineWidth = 1;
            ctx.strokeRect(x0 + .5, y0 + .5, bw3 - 1, 14);
        }
        ctx.fillStyle = t.solid ? "#06131f" : t.color;
        ctx.textAlign = "center";
        ctx.fillText(t.text, x0 + bw3/2, y0 + 10.5);
    });

    ctx.fillStyle = "#7f97b6"; ctx.font = "11px system-ui,sans-serif";
    if(dates.length){
        ctx.textAlign = "left";
        ctx.fillText(dates[0], L, H-16);
        ctx.textAlign = "center";
        ctx.fillText(dates[Math.floor(n/2)], L + (R-L)/2, H-16);
        ctx.textAlign = "right";
        ctx.fillText(dates[n-1], R + 6, H-16);
    }

    if(hoverIdx >= 0 && hoverIdx < n){
        var hx = X(hoverIdx);
        ctx.setLineDash([4,4]); ctx.strokeStyle = "rgba(126,164,214,.55)"; ctx.lineWidth = 1;
        ctx.beginPath(); ctx.moveTo(hx, T - 6); ctx.lineTo(hx, VB); ctx.stroke();
        if(mouseY !== null && mouseY !== undefined && mouseY > T && mouseY < B){
            ctx.beginPath(); ctx.moveTo(L, mouseY); ctx.lineTo(R, mouseY); ctx.stroke();
            var pv = vmax - (mouseY - T)/(B - T) * (vmax - vmin);
            ctx.setLineDash([]);
            ctx.fillStyle = "rgba(24,42,62,.95)";
            ctx.fillRect(L - 62, mouseY - 8, 54, 16);
            ctx.fillStyle = "#b9cfe8"; ctx.font = "10px system-ui,sans-serif";
            ctx.textAlign = "right";
            ctx.fillText(pv.toFixed(2), L - 10, mouseY + 4);
            ctx.setLineDash([4,4]);
        }
        ctx.setLineDash([]);

        var o2 = opens[hoverIdx], c2 = closes[hoverIdx];
        var hi2 = highs[hoverIdx] || c2, lo2 = lows[hoverIdx] || c2;
        var pct = (hoverIdx > 0 && closes[hoverIdx-1]) ? (c2 - closes[hoverIdx-1]) / closes[hoverIdx-1] * 100 : 0;
        var upColor = (pct >= 0) ? "#ff7b7b" : "#4ade80";
        var l1 = dates[hoverIdx] || "";
        var l2 = "开 " + fx(o2) + "   高 " + fx(hi2) + "   低 " + fx(lo2) + "   收 " + fx(c2);
        var l3 = (pct>=0?"+":"") + pct.toFixed(2) + "%    量 " + fx(vols[hoverIdx]) + " 万手";
        ctx.font = "11.5px system-ui,sans-serif";
        var w1 = ctx.measureText(l1).width, w2 = ctx.measureText(l2).width, w3 = ctx.measureText(l3).width;
        var bw2 = Math.max(w1, w2, w3) + 28;
        var bh3 = 58;
        var bx2 = hx + 16;
        if(bx2 + bw2 > W - 10){ bx2 = hx - bw2 - 16; }
        if(bx2 < 8){ bx2 = 8; }
        var by2 = T - 56;
        ctx.fillStyle = "rgba(9,19,31,.95)";
        roundRect(ctx, bx2, by2, bw2, bh3, 9);
        ctx.fill();
        ctx.strokeStyle = "#2c4a6b"; ctx.lineWidth = 1;
        roundRect(ctx, bx2, by2, bw2, bh3, 9);
        ctx.stroke();

        ctx.textAlign = "left";
        ctx.font = "600 11.5px system-ui,sans-serif";
        ctx.fillStyle = "#eaf3ff";
        ctx.fillText(l1, bx2 + 14, by2 + 18);
        ctx.font = "11px system-ui,sans-serif";
        ctx.fillStyle = "#9fb6d4";
        ctx.fillText(l2, bx2 + 14, by2 + 34);
        ctx.fillStyle = upColor;
        ctx.fillText(l3, bx2 + 14, by2 + 50);
    }
}

(function(){
    ["S2", "S1"].forEach(function(which){
        var cv = document.getElementById(which === "S1" ? "cvS1" : "cvS2");
        if(!cv){ return; }
        cv.addEventListener("mousemove", function(e){
            if(!CHART.d){ return; }
            var r = cv.getBoundingClientRect();
            var x = (e.clientX - r.left) * (cv.width / r.width);
            var y = (e.clientY - r.top) * (cv.height / r.height);
            var vw = viewWindow(CHART.d);
            var n = vw.n;
            if(!n){ return; }
            var L = 66, R = cv.width - 92;
            var idx = Math.round((x - L)/(R - L) * (n-1));
            if(x < L - 12 || x > R + 12){ idx = -1; }
            if(idx < 0){ idx = -1; }
            if(idx > n-1){ idx = n-1; }
            drawChart(which, idx, y);
        });
        cv.addEventListener("mouseleave", function(){
            if(CHART.d){ drawChart(which, -1, null); }
        });
    });
})();

renderSchemeSel();
applyFilter();
initAuth();
syncRepHead();

/* —— 自动更新：经 http 访问时每 60 秒比对文件版本，变了自动刷新 —— */
(function(){
    var tip = document.getElementById("autoTip");
    function setTip(t, ok){
        if(!tip){ return; }
        tip.innerHTML = t;
        tip.style.color = ok ? "#4ade80" : "#6b86a6";
    }
    if(location.protocol === "file:"){
        setTip("自动更新：仅经 http 访问时生效（当前为本地文件，需手动刷新）", false);
        return;
    }
    var baseVer = null;
    var api = location.origin + "/api/board_ver";
    function ping(){
        fetch(api, {cache:"no-store"}).then(function(r){ return r.json(); }).then(function(j){
            if(!j || !j.ok){ return; }
            if(baseVer === null){
                baseVer = j.ver;
                setTip("自动更新：已连接，每 60 秒检查 · 数据 " + (j.date || "") + " · 命中 " + (j.count || 0) + " 只", true);
                return;
            }
            if(j.ver !== baseVer){
                setTip("发现新数据，正在刷新…", true);
                setTimeout(function(){ location.reload(); }, 300);
            }
        }).catch(function(){
            setTip("自动更新：服务未响应，请确认 register_server 在运行", false);
        });
    }
    ping();
    setInterval(ping, 60000);
})();
</script>
</body>
</html>
"""


HIST_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "history")
HIST_KEEP = 30


def history_bar(data_date):
    """生成顶部「历史回看」日期条：列出 history 目录里已存档的交易日"""
    dates = []
    try:
        for f in os.listdir(HIST_DIR):
            if f.startswith("海龟看板_") and f.endswith(".html"):
                d = f[len("海龟看板_"):-5]
                # 只认标准 YYYY-MM-DD；_prepatch 之类的临时存档不上日期条
                if len(d) == 10 and d[4] == "-" and d[7] == "-" and d.replace("-", "").isdigit():
                    dates.append(d)
    except Exception:
        pass
    if data_date not in dates:
        dates.append(data_date)
    dates = sorted(set(dates), reverse=True)[:HIST_KEEP]

    parts = ['<span class="hb-lbl">历史回看</span>']
    for d in dates:
        if d == data_date:
            parts.append('<span class="hb-cur">%s（当前）</span>' % d)
        else:
            if WEB:
                url = "history/" + urllib.parse.quote("海龟看板_%s.html" % d)
            else:
                path = os.path.join(HIST_DIR, "海龟看板_%s.html" % d).replace("\\", "/")
                url = "file:///" + urllib.parse.quote(path, safe="/:")
            parts.append('<a href="%s" target="_blank">%s</a>' % (url, d))
    return "".join(parts)


def save_history(html_path, data_date):
    """把当天的看板另存到 history 目录，并清理过老存档"""
    try:
        os.makedirs(HIST_DIR, exist_ok=True)
        dst = os.path.join(HIST_DIR, "海龟看板_%s.html" % data_date)
        shutil.copy2(html_path, dst)
        files = sorted([f for f in os.listdir(HIST_DIR)
                        if f.startswith("海龟看板_") and f.endswith(".html")
                        and len(f) == len("海龟看板_YYYY-MM-DD.html")])
        for f in files[:-HIST_KEEP]:
            try:
                os.remove(os.path.join(HIST_DIR, f))
            except Exception:
                pass
        return dst
    except Exception:
        return None


def output_dir():
    """看板输出目录：有桌面就用桌面（Windows 本机）；
    没有桌面（Linux 云主机 / 无 GUI 环境）就落到脚本目录下 web/，供 HTTP 服务分发。
    可用环境变量 TURTLE_OUT 强制指定。"""
    env = os.environ.get("TURTLE_OUT")
    if env:
        os.makedirs(env, exist_ok=True)
        return env
    if os.name == "nt":
        desktop = os.path.join(os.path.expanduser("~"), "Desktop")
        if os.path.isdir(desktop):
            sub = os.path.join(desktop, "海龟")
            try:
                os.makedirs(sub, exist_ok=True)
                return sub
            except Exception:
                return desktop
    web = os.path.join(os.path.dirname(os.path.abspath(__file__)), "web")
    os.makedirs(web, exist_ok=True)
    return web


SNAP_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "snap")
SNAP_FIELDS = ["c", "n", "b", "ex", "p", "pc", "hi", "p0", "sp", "p1", "p2", "p3",
               "u0", "u1", "u2", "u3", "ss", "avg", "fs", "ct", "cp", "nt",
               "mv", "fmv", "amt", "tor", "t5", "sig", "stx", "tg", "adv",
               "atr", "h10", "h55", "out", "l10", "l20"]


def snap_row_from_result(r, data_date):
    """把一只命中股压成一份「历史快照行」，字段与 load_hist_signals 的 rows 一致。"""
    def num(v, nd=2):
        try:
            return round(float(v), nd)
        except Exception:
            return None

    def itg(v):
        try:
            return int(round(float(v)))
        except Exception:
            return None

    tg = "|".join(re.findall(r"[✔⚠][^,}\s'\"]+", str(r.get("tags") or "")))
    adv = str(r.get("advise") or "").strip()
    vals = {
        "c": str(r.get("ts_code") or "").strip(), "n": str(r.get("name") or "").strip(),
        "b": str(r.get("board") or "").strip(), "ex": str(r.get("exchange") or "").strip(),
        "p": num(r.get("close")), "pc": num(r.get("pct_chg")), "hi": num(r.get("high_today")),
        "p0": num(r.get("p0")), "sp": num(r.get("stop_price")),
        "p1": num(r.get("p1")), "p2": num(r.get("p2")), "p3": num(r.get("p3")),
        "u0": itg(r.get("u0")), "u1": itg(r.get("u1")), "u2": itg(r.get("u2")), "u3": itg(r.get("u3")),
        "ss": itg(r.get("sum_share")), "avg": num(r.get("avg_price")), "fs": num(r.get("full_stop")),
        "ct": num(r.get("cost_total")), "cp": num(r.get("capital_pct")),
        "nt": num(r.get("next_trigger_pct")),
        "mv": num(r.get("total_mv")), "fmv": num(r.get("float_mv")), "amt": num(r.get("amount_yi")),
        "tor": num(r.get("turnover_rate")), "t5": num(r.get("turn5_mean")),
        "sig": 2 if num(r.get("signal")) == 2 else 1,
        "stx": str(r.get("signal_text") or "").strip(), "tg": tg, "adv": adv,
        "atr": num(r.get("atr"), 3), "h10": num(r.get("h10")), "h55": num(r.get("h55")),
        "out": num(r.get("out_pct")), "l10": num(r.get("l10_exit")), "l20": num(r.get("l20_exit")),
    }
    return [vals.get(k) for k in SNAP_FIELDS]


def save_snap(results, data_date):
    """每日落一份极简快照 snap/turtle_YYYYMMDD.json：
    只存「重复出现 / 历史命中查询」需要的字段，一天几百 KB，进仓库不心疼。
    （老的 turtle_YYYYMMDD.csv 被 .gitignore 排除，云端跑完根本进不了仓库，
      所以重复出现统计以前一直是 0 —— 这里换成 snap 目录放行。）"""
    try:
        if not results:
            return None
        os.makedirs(SNAP_DIR, exist_ok=True)
        dst = os.path.join(SNAP_DIR, "turtle_%s.json" % data_date.replace("-", ""))
        payload = {"d": data_date, "f": SNAP_FIELDS,
                   "rows": [snap_row_from_result(r, data_date) for r in results]}
        with open(dst, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, ensure_ascii=False, separators=(",", ":"))
        # 只留最近 60 个交易日的快照，控制仓库体积
        files = sorted([x for x in os.listdir(SNAP_DIR)
                        if re.match(r"^turtle_\d{8}\.json$", x)])
        for x in files[:-60]:
            try:
                os.remove(os.path.join(SNAP_DIR, x))
            except Exception:
                pass
        return dst
    except Exception as e:
        print("   [warn] 快照写入失败：%s" % e)
        return None


def load_hist_signals(exclude_date=None, keep=HIST_KEEP, limit=5000):
    """把历史快照 CSV 汇总成「快速查找」用的历史命中表（精简字段，控制体积）

    数据来源：与本脚本同目录的 turtle_YYYYMMDD.csv（每日收盘后自动落一份）。
    exclude_date 用于剔除当日快照，避免和当前名单重复。
    """
    base = os.path.dirname(os.path.abspath(__file__))
    files = []
    try:
        for fn in os.listdir(base):
            m = re.match(r"^turtle_(\d{8})\.csv$", fn)
            if m:
                files.append((m.group(1), fn))
    except Exception:
        return {"rows": [], "days": 0, "from": "", "to": ""}
    files.sort(reverse=True)

    def fnum(x):
        try:
            v = float(str(x).strip())
            return round(v, 2)
        except Exception:
            return None

    def inum(x):
        try:
            return int(round(float(str(x).strip())))
        except Exception:
            return None

    def tgtext(r):
        """老快照 CSV 是手工拼逗号写的，tags 里有逗号会把列挤乱，
        所以把 tags/advise/score 以及溢出的尾部字段拼起来，用正则抓标签。"""
        blob = [str(r.get("tags") or ""), str(r.get("advise") or ""), str(r.get("score") or "")]
        blob += [str(x) for x in (r.get(None) or [])]
        s = " ".join(blob)
        parts = re.findall(r"[✔⚠][^,}\s'\"]+", s)
        if parts:
            return "|".join(parts)
        return "无匹配" if "无匹配" in s else ""

    def advtext(r):
        av = (r.get("advise") or "").strip()
        if av and ("'" not in av) and (":" not in av) and ("{" not in av) and ("}" not in av):
            return av
        for e in (r.get(None) or []):
            s = str(e).strip()
            if s and re.search(r"[\u4e00-\u9fa5]{3,}", s) and (":" not in s) and ("'" not in s):
                return s
        return ""

    rows = []
    seen = set()
    for ymd, fn in files[:keep]:
        try:
            with open(os.path.join(base, fn), "r", encoding="utf-8-sig", newline="") as fh:
                for r in csv.DictReader(fh):
                    code = (r.get("ts_code") or "").strip()
                    if not code:
                        continue
                    ymd_date = "%s-%s-%s" % (ymd[:4], ymd[4:6], ymd[6:8])
                    d = (r.get("trade_date") or "").strip()
                    if re.match(r"^\d{8}$", d):
                        d = "%s-%s-%s" % (d[:4], d[4:6], d[6:8])
                    if not d:
                        d = ymd_date
                    elif d != ymd_date:
                        continue  # 快照里夹带的旧日期脏行，按文件日期为准丢掉
                    if exclude_date and d == exclude_date:
                        continue
                    key = (code, d)
                    if key in seen:
                        continue
                    seen.add(key)
                    rows.append({
                        "d": d, "c": code, "n": (r.get("name") or "").strip(),
                        "py": py_initials((r.get("name") or "").strip()),
                        "b": (r.get("board") or "").strip(),
                        "ex": (r.get("exchange") or "").strip(),
                        "p": fnum(r.get("close")), "pc": fnum(r.get("pct_chg")),
                        "hi": fnum(r.get("high_today")),
                        "p0": fnum(r.get("p0")), "sp": fnum(r.get("stop_price")),
                        "p1": fnum(r.get("p1")), "p2": fnum(r.get("p2")), "p3": fnum(r.get("p3")),
                        "u0": inum(r.get("u0")), "u1": inum(r.get("u1")),
                        "u2": inum(r.get("u2")), "u3": inum(r.get("u3")),
                        "ss": inum(r.get("sum_share")), "avg": fnum(r.get("avg_price")),
                        "fs": fnum(r.get("full_stop")),
                        "ct": fnum(r.get("cost_total")), "cp": fnum(r.get("capital_pct")),
                        "nt": fnum(r.get("next_trigger_pct")),
                        "mv": fnum(r.get("total_mv")), "fmv": fnum(r.get("float_mv")),
                        "amt": fnum(r.get("amount_yi")),
                        "tor": fnum(r.get("turnover_rate")), "t5": fnum(r.get("turn5_mean")),
                        "sig": 2 if fnum(r.get("signal")) == 2 else 1,
                        "stx": (r.get("signal_text") or "").strip(),
                        "tg": tgtext(r),
                        "adv": advtext(r),
                        "atr": fnum(r.get("atr")),
                        "h10": fnum(r.get("h10")), "h55": fnum(r.get("h55")),
                        "out": fnum(r.get("out_pct")),
                        "l10": fnum(r.get("l10_exit")), "l20": fnum(r.get("l20_exit")),
                    })
        except Exception:
            continue

    # ===== 再读 snap 目录的极简快照（云端每天新增一份，重复出现靠它）=====
    snaps = []
    try:
        for fn in os.listdir(SNAP_DIR):
            m = re.match(r"^turtle_(\d{8})\.json$", fn)
            if m:
                snaps.append((m.group(1), fn))
    except Exception:
        snaps = []
    snaps.sort(reverse=True)
    for ymd, fn in snaps[:max(keep, 60)]:
        try:
            with open(os.path.join(SNAP_DIR, fn), "r", encoding="utf-8") as fh:
                obj = json.load(fh)
        except Exception:
            continue
        flds = obj.get("f") or SNAP_FIELDS
        d = obj.get("d") or "%s-%s-%s" % (ymd[:4], ymd[4:6], ymd[6:8])
        if exclude_date and d == exclude_date:
            continue
        for arr in (obj.get("rows") or []):
            try:
                rec = dict(zip(flds, arr))
            except Exception:
                continue
            code = (rec.get("c") or "").strip()
            if not code:
                continue
            key = (code, d)
            if key in seen:
                continue
            seen.add(key)
            rec["d"] = d
            rec["py"] = py_initials(rec.get("n") or "")
            rows.append(rec)

    rows.sort(key=lambda x: (x["d"], x["tor"] or 0), reverse=True)

    # 重复出现统计（用全量算，别被下面的展示条数截断，否则「近 N 个交易日」会缩水）：同一只股票在历史快照里出现几次、哪些天（近的在前）
    rep = {}
    for x in rows:
        it = rep.get(x["c"])
        if it is None:
            it = {"c": x["c"], "n": x["n"], "b": x["b"], "ds": []}
            rep[x["c"]] = it
        it["ds"].append(x["d"])
    for it in rep.values():
        it["ds"] = sorted(set(it["ds"]), reverse=True)
        it["k"] = len(it["ds"])
    rep_list = sorted(rep.values(), key=lambda v: (-v["k"], v["ds"][0] if v["ds"] else ""), reverse=False)

    dates = sorted({x["d"] for x in rows}, reverse=True)
    if len(rows) > limit:
        rows = rows[:limit]  # 只影响页面里的「历史命中」明细表，不影响上面的重复统计
    return {"rows": rows, "days": len(dates),
            "from": dates[-1] if dates else "", "to": dates[0] if dates else "",
            "rep": rep_list}


def hist_href(hist):
    """给前端补一个 history 目录的 file:// 前缀，用于「在该日看板里看 K 线」跳转。
    历史存档里存着当日完整 rawData（含 K 线序列与综合研判），直接带 #代码 打开即可定位。"""
    try:
        if WEB:
            hist["base"] = "history/" + urllib.parse.quote("海龟看板_")
        else:
            pre = os.path.join(HIST_DIR, "海龟看板_").replace("\\", "/")
            hist["base"] = "file:///" + urllib.parse.quote(pre, safe="/:")
    except Exception:
        hist["base"] = ""
    return hist


MV_CSS = """<style>
.mv-panel {margin:12px 0 14px;border:1px solid #2f6ea855;border-radius:12px;
  background:linear-gradient(180deg,#0f1a29,#0b131f 70%);padding:0 13px;}
.mv-head {display:flex;align-items:center;gap:10px;padding:11px 0;cursor:pointer;
  font-size:13px;color:#bfe0ff;flex-wrap:wrap;}
.mv-head b {color:#7fd3ff;font-size:13.5px;}
.mv-head .mv-cnt {background:#0f2c42;border:1px solid #2f6ea8;color:#7fd3ff;border-radius:999px;
  padding:1px 9px;font-size:11.5px;}
.mv-head .mv-note {font-size:11.5px;color:#8298b0;}
.mv-head .mv-fold {margin-left:auto;font-size:11.5px;color:#8298b0;}
.mv-tabs {display:flex;gap:8px;flex-wrap:wrap;padding:2px 0 10px;}
.mv-tab {background:#101d2c;border:1px solid #24405c;color:#9fb6d4;border-radius:999px;
  padding:4px 13px;font-size:12px;cursor:pointer;transition:.15s;}
.mv-tab:hover {border-color:#2f6ea8;color:#d6ecff;}
.mv-tab.on {background:#123049;border-color:#3a86c8;color:#9fd8ff;font-weight:600;}
.mv-pane {display:none;padding-bottom:12px;}
.mv-pane.on {display:block;}
.mv-tip {font-size:11.5px;color:#7d92aa;padding:0 0 8px;}
.mv-tbl {max-height:430px;overflow:auto;border:1px solid #1f3550;border-radius:9px;}
.mv-tbl table {width:100%;border-collapse:collapse;font-size:12px;background:#0b131f;}
.mv-tbl thead th {position:sticky;top:0;background:linear-gradient(180deg,#14263a,#0f1c2b);
  color:#9fd8ff;font-weight:600;padding:8px 9px;text-align:left;white-space:nowrap;
  border-bottom:1px solid #1f3550;cursor:pointer;}
.mv-tbl tbody td {padding:7px 9px;border-bottom:1px solid #16222f;white-space:nowrap;color:#cfdcec;}
.mv-tbl tbody tr:nth-child(even) {background:#0e1826;}
.mv-tbl tbody tr:hover {background:#14263a;}
.mv-tag {display:inline-block;border-radius:5px;padding:0 6px;font-size:11px;margin-right:4px;
  background:#123049;border:1px solid #2f6ea8;color:#9fd8ff;}
.mv-tag.hot {background:#3a2410;border-color:#8a5a1e;color:#ffc978;}
.mv-tag.warn {background:#3a1414;border-color:#7c2b2b;color:#ff9b85;}
.mv-empty {color:#4c5a6b;padding:14px;font-size:12px;}
</style>"""


def move_panel():
    """异动雷达面板：量价异动 / 贴近突破 / 破位预警"""
    rows = list(MOVE_ROWS)
    if not rows:
        return ('<div class="mv-panel" id="mvPanel"><div class="mv-head">'
                '<span>⚡ 异动雷达</span><b>0 只</b>'
                '<span class="mv-note">本次运行没有采集到异动数据。</span></div></div>')

    # 1) 量价异动
    mv = [r for r in rows
          if r["amt_ratio"] >= 1.8 or r["tor_ratio"] >= 2.0
          or abs(r["gap"]) >= 3 or r["amp"] >= 8]
    mv.sort(key=lambda r: -r["amt_ratio"])
    mv = mv[:80]

    # 2) 贴近突破（距 55 日高 3% 以内、且当天还没突破）
    near = [r for r in rows if -0.01 <= r["d55"] <= 3.0 and r["close"] < r["hi55"]]
    near.sort(key=lambda r: r["d55"])
    near = near[:80]

    # 3) 破位预警（收盘跌破 20 日最低）
    bad = [r for r in rows if r["brk"] < 0]
    bad.sort(key=lambda r: r["brk"])
    bad = bad[:80]

    def pct_html(v):
        if v > 0:
            return '<span class="up">+%.2f%%</span>' % v
        if v < 0:
            return '<span class="dn">%.2f%%</span>' % v
        return "0.00%"

    b1 = []
    for r in mv:
        tags = []
        if r["amt_ratio"] >= 1.8:
            tags.append('<span class="mv-tag hot">放量%.1f倍</span>' % r["amt_ratio"])
        if r["tor_ratio"] >= 2.0:
            tags.append('<span class="mv-tag">换手%.1f倍</span>' % r["tor_ratio"])
        if r["gap"] >= 3:
            tags.append('<span class="mv-tag hot">跳空高开%.1f%%</span>' % r["gap"])
        elif r["gap"] <= -3:
            tags.append('<span class="mv-tag warn">跳空低开%.1f%%</span>' % r["gap"])
        if r["amp"] >= 8:
            tags.append('<span class="mv-tag">振幅%.1f%%</span>' % r["amp"])
        b1.append(
            '<tr>'
            f'<td data-v="{r["code"]}">{r["code"]}</td>'
            f'<td data-v="{r["name"]}">{r["name"]}</td>'
            f'<td data-v="{r["board"]}">{r["board"]}</td>'
            f'<td data-v="{r["close"]:.2f}">{r["close"]:.2f}</td>'
            f'<td data-v="{r["pct"]:.2f}">{pct_html(r["pct"])}</td>'
            f'<td data-v="{r["amt_yi"]:.2f}">{r["amt_yi"]:.2f}</td>'
            f'<td data-v="{r["amt_ratio"]:.2f}">{r["amt_ratio"]:.2f}</td>'
            f'<td data-v="{r["tor"]:.2f}">{r["tor"]:.2f}</td>'
            f'<td data-v="{r["tor_ratio"]:.2f}">{r["tor_ratio"]:.2f}</td>'
            f'<td data-v="{r["amp"]:.1f}">{r["amp"]:.1f}%</td>'
            f'<td data-v="{r["gap"]:.1f}">{r["gap"]:+.1f}%</td>'
            f'<td>{"".join(tags)}</td></tr>')

    b2 = []
    for r in near:
        b2.append(
            '<tr>'
            f'<td data-v="{r["code"]}">{r["code"]}</td>'
            f'<td data-v="{r["name"]}">{r["name"]}</td>'
            f'<td data-v="{r["board"]}">{r["board"]}</td>'
            f'<td data-v="{r["close"]:.2f}">{r["close"]:.2f}</td>'
            f'<td data-v="{r["pct"]:.2f}">{pct_html(r["pct"])}</td>'
            f'<td data-v="{r["hi55"]:.2f}">{r["hi55"]:.2f}</td>'
            f'<td data-v="{r["d55"]:.2f}">{r["d55"]:.2f}%</td>'
            f'<td data-v="{r["d20"]:.2f}">{r["d20"]:.2f}%</td>'
            f'<td data-v="{r["amt_yi"]:.2f}">{r["amt_yi"]:.2f}</td>'
            f'<td data-v="{r["tor"]:.2f}">{r["tor"]:.2f}</td>'
            f'<td data-v="{r["amt_ratio"]:.2f}">{r["amt_ratio"]:.2f}</td></tr>')

    b3 = []
    for r in bad:
        tag = ('<span class="mv-tag warn">跌破20日低点</span>' if r["brk"] < -3
               else '<span class="mv-tag">跌破20日低点</span>')
        b3.append(
            '<tr>'
            f'<td data-v="{r["code"]}">{r["code"]}</td>'
            f'<td data-v="{r["name"]}">{r["name"]}</td>'
            f'<td data-v="{r["board"]}">{r["board"]}</td>'
            f'<td data-v="{r["close"]:.2f}">{r["close"]:.2f}</td>'
            f'<td data-v="{r["pct"]:.2f}">{pct_html(r["pct"])}</td>'
            f'<td data-v="{r["lo20"]:.2f}">{r["lo20"]:.2f}</td>'
            f'<td data-v="{r["brk"]:.2f}">{r["brk"]:.2f}%</td>'
            f'<td data-v="{r["atr"]:.2f}">{r["atr"]:.2f}</td>'
            f'<td data-v="{r["d55"]:.2f}">{r["d55"]:.2f}%</td>'
            f'<td>{tag}</td></tr>')

    head_t1 = ('<tr><th onclick="mvSort(this,0)">代码</th><th onclick="mvSort(this,1)">名称</th>'
               '<th onclick="mvSort(this,2)">板块</th><th onclick="mvSort(this,3)">现价</th>'
               '<th onclick="mvSort(this,4)">涨幅</th><th onclick="mvSort(this,5)">成交额(亿)</th>'
               '<th onclick="mvSort(this,6)">放量倍数</th><th onclick="mvSort(this,7)">换手%</th>'
               '<th onclick="mvSort(this,8)">换手倍数</th><th onclick="mvSort(this,9)">振幅</th>'
               '<th onclick="mvSort(this,10)">跳空</th><th>异动信号</th></tr>')
    head_t2 = ('<tr><th onclick="mvSort(this,0)">代码</th><th onclick="mvSort(this,1)">名称</th>'
               '<th onclick="mvSort(this,2)">板块</th><th onclick="mvSort(this,3)">现价</th>'
               '<th onclick="mvSort(this,4)">涨幅</th><th onclick="mvSort(this,5)">55日高</th>'
               '<th onclick="mvSort(this,6)">距55日高</th><th onclick="mvSort(this,7)">距20日高</th>'
               '<th onclick="mvSort(this,8)">成交额(亿)</th><th onclick="mvSort(this,9)">换手%</th>'
               '<th onclick="mvSort(this,10)">放量倍数</th></tr>')
    head_t3 = ('<tr><th onclick="mvSort(this,0)">代码</th><th onclick="mvSort(this,1)">名称</th>'
               '<th onclick="mvSort(this,2)">板块</th><th onclick="mvSort(this,3)">现价</th>'
               '<th onclick="mvSort(this,4)">涨幅</th><th onclick="mvSort(this,5)">20日低点</th>'
               '<th onclick="mvSort(this,6)">跌破幅度</th><th onclick="mvSort(this,7)">ATR</th>'
               '<th onclick="mvSort(this,8)">距55日高</th><th>提示</th></tr>')

    def pane(idx, thead, body, tip, empty_txt):
        inner = ('<div class="mv-tbl"><table><thead>%s</thead><tbody>%s</tbody></table></div>'
                 % (thead, "".join(body))) if body else '<div class="mv-empty">%s</div>' % empty_txt
        return ('<div class="mv-pane%s" id="mvPane%d"><div class="mv-tip">%s</div>%s</div>'
                % (" on" if idx == 0 else "", idx, tip, inner))

    html = MV_CSS + (
        '<div class="mv-panel" id="mvPanel">'
        '<div class="mv-head" onclick="mvToggle()">'
        '<span>⚡ 异动雷达</span><b>%d 只</b>'
        '<span class="mv-cnt">量价 %d</span><span class="mv-cnt">贴近突破 %d</span>'
        '<span class="mv-cnt">破位 %d</span>'
        '<span class="mv-note">看的是全市场 %d 只（不止命中名单），点表头可排序</span>'
        '<span class="mv-fold" id="mvFold">展开 ▾</span></div>'
        '<div id="mvBody" style="display:none">'
        '<div class="mv-tabs">'
        '<button class="mv-tab on" onclick="mvTab(this,0)">量价异动 %d</button>'
        '<button class="mv-tab" onclick="mvTab(this,1)">贴近突破观察 %d</button>'
        '<button class="mv-tab" onclick="mvTab(this,2)">破位预警 %d</button>'
        '</div>'
        '%s%s%s'
        '<script>'
        'function mvToggle(){var b=document.getElementById("mvBody");'
        'var f=document.getElementById("mvFold");var o=b.style.display==="none";'
        'b.style.display=o?"block":"none";f.textContent=o?"收起 ▴":"展开 ▾";}'
        'function mvTab(btn,i){var p=btn.parentNode.parentNode;'
        'var ts=p.querySelectorAll(".mv-tab");for(var k=0;k<ts.length;k++){ts[k].className="mv-tab";}'
        'btn.className="mv-tab on";var ps=p.querySelectorAll(".mv-pane");'
        'for(var k=0;k<ps.length;k++){ps[k].className="mv-pane";}'
        'document.getElementById("mvPane"+i).className="mv-pane on";}'
        'function mvSort(th,col){var t=th.closest("table"),tb=t.tBodies[0];'
        'var rs=Array.prototype.slice.call(tb.rows);var asc=(th.dataset.asc!=="1");'
        'for(var i=0;i<t.tHead.rows[0].cells.length;i++){t.tHead.rows[0].cells[i].dataset.asc="";}'
        'th.dataset.asc=asc?"1":"0";'
        'rs.sort(function(a,b){var x=a.cells[col]?a.cells[col].dataset.v:"";'
        'var y=b.cells[col]?b.cells[col].dataset.v:"";var nx=parseFloat(x),ny=parseFloat(y);'
        'if(!isNaN(nx)&&!isNaN(ny)){return asc?nx-ny:ny-nx;}'
        'return asc?String(x).localeCompare(String(y)):String(y).localeCompare(String(x));});'
        'rs.forEach(function(r){tb.appendChild(r);});}'
        '</script>'
        '</div></div>'
        % (len(mv) + len(near) + len(bad), len(mv), len(near), len(bad), len(rows),
           len(mv), len(near), len(bad),
           pane(0, head_t1, b1,
                '放量倍数＝当日成交额 ÷ 前 5 日均额；换手倍数＝当日换手 ÷ 前 5 日均换手；跳空＝今开相对昨收。'
                '只挑异动最明显的 80 只，按放量倍数排序。', '今天没有明显量价异动。'),
           pane(1, head_t2, b2,
                '收盘价距 55 日高点 3% 以内、且今天还没突破的票——明天一旦放量站上 55 日高，就是系统 2 入场信号。'
                '按距 55 日高的距离从近到远排，最多 80 只。', '暂时没有贴近 55 日高点的票。'),
           pane(2, head_t3, b3,
                '收盘已跌破前 20 个交易日最低价，对应海龟系统的 20 日离场线。持仓遇到这批票要按纪律处理，'
                '按跌破幅度从大到小排，最多 80 只。', '今天没有跌破 20 日低点的票。')))
    return html


def build_html(results, pos_rows, data_date, scanned, out_name=OUT_NAME):
    hist = load_hist_signals(data_date)
    rep_map = {it["c"]: it for it in hist.get("rep", [])}

    # 拼音首字母：供「快速查找」按名称首字母搜（如 ZTDZ → 证通电子）
    for r in results:
        if not r.get("py"):
            r["py"] = py_initials(r.get("name"))

    # ===== 重复出现：同一标的在近 N 个交易日反复上榜 =====
    day_list = sorted({x["d"] for x in hist.get("rows", [])}, reverse=True)
    day_idx = {d: i for i, d in enumerate(day_list)}
    rep_hits = []
    for idx, r in enumerate(results):
        it = rep_map.get(r["ts_code"])
        if not it:
            continue
        total = it["k"] + 1
        if total < 2:
            continue
        last = it["ds"][0] if it["ds"] else ""
        gap = (day_idx[last] + 1) if last in day_idx else None
        rep_hits.append({"i": idx, "r": r, "t": total, "gap": gap,
                         "ds": it["ds"], "it": it})
    rep_hits.sort(key=lambda x: (-x["t"], -x["r"]["pct_chg"]))

    def rep_badge(code):
        """名称后的「重N」角标：N = 今日 + 近 30 交易日累计出现次数。"""
        it = rep_map.get(code)
        if not it:
            return ""
        total = it["k"] + 1
        if total < 2:
            return ""
        lvl = "hi" if total >= 5 else ("mid" if total >= 3 else "lo")
        ds = " / ".join(d[5:] for d in it["ds"][:6])
        more = "…" if len(it["ds"]) > 6 else ""
        tip = "近 %d 个交易日累计出现 %d 次（含今日）\n历史：%s%s" % (
            hist.get("days", 0), total, ds, more)
        return ('<span class="rep-b rep-%s" title="%s">重%d</span>'
                % (lvl, tip.replace('"', "&quot;"), total))

    def tag_html(tags):
        parts = []
        for t in tags:
            if isinstance(t, dict):
                k = t.get("k", "none")
                tx = t.get("t", "")
            else:
                k, tx = "good", str(t)
            parts.append('<span class="tag-%s">%s</span>' % (k, tx))
        return " ".join(parts)

    # ===== 三层分组：交易所 → 换手率档 → 突破周期 =====
    EX_ORDER = ["上交所", "深交所", "北交所"]
    TOR_LABEL = ["换手率 ≥ 5%", "换手率 &lt; 5%"]
    SIG_ORDER = [(2, "55日突破"), (1, "20日突破")]

    groups = {}
    for i, r in enumerate(results):
        ex = r.get("exchange") or get_exchange(r["ts_code"])
        tb = 0 if r["turnover_rate"] >= 5 else 1
        groups.setdefault((ex, tb, r["signal"]), []).append((i, r))

    TABLE_HEAD = (
        "<div class='tbl-wrap'><table><thead><tr>"
        "<th class='col-rn'>#</th>"
        "<th onclick='sortCol(this,1)'>板块</th>"
        "<th onclick='sortCol(this,2)'>代码</th>"
        "<th onclick='sortCol(this,3)'>名称</th>"
        "<th class='col-rep' onclick='sortCol(this,4)'>重</th>"
        "<th onclick='sortCol(this,5)'>现价</th>"
        "<th onclick='sortCol(this,6)'>涨幅</th>"
        "<th onclick='sortCol(this,7)'>首仓价</th>"
        "<th onclick='sortCol(this,8)'>首仓止损</th>"
        "<th onclick='sortCol(this,9)'>加满止损</th>"
        "<th onclick='sortCol(this,10)'>总市值(亿)</th>"
        "<th onclick='sortCol(this,11)'>成交额(亿)</th>"
        "<th onclick='sortCol(this,12)'>换手率%</th>"
        "<th>标签</th>"
        "<th onclick='sortCol(this,14)'>信号</th>"
        "<th onclick='sortCol(this,15)'>建议</th>"
        "</tr></thead><tbody>__ROWS__</tbody></table></div>"
    )

    def rows_html(pairs, extra=""):
        trs = []
        for i, r in pairs:
            pc = r["pct_chg"]
            if pc > 0:
                pct_html = '<span class="up">+%.2f%%</span>' % pc
            elif pc < 0:
                pct_html = '<span class="dn">%.2f%%</span>' % pc
            else:
                pct_html = "0.00%"
            rep_t = rep_map.get(r["ts_code"], {}).get("k", 0) + 1
            cells = [
                (r["board"], r["board"]),
                (r["ts_code"], r["ts_code"]),
                (r["name"], r["name"]),
                (rep_t, (rep_badge(r["ts_code"]) if rep_t >= 2 else '<span class="rep-none">—</span>')),
                (r["close"], r["close"]),
                (pc, pct_html),
                (r["p0"], '<span class="price-buy">%.2f</span>' % r["p0"]),
                (r["stop_price"], '<span class="price-stop">%.2f</span>' % r["stop_price"]),
                (r["full_stop"], '<span class="price-stop">%.2f</span>' % r["full_stop"]),
                (r["total_mv"], r["total_mv"]),
                (r["amount_yi"], r["amount_yi"]),
                (r["turnover_rate"], r["turnover_rate"]),
                ("", tag_html(r["tags"])),
                (r["signal_text"], '<span class="signal-badge">%s</span>' % r["signal_text"]),
                (r["advise"], '<span class="%s">%s</span>'
                 % ("advise-warn" if "谨慎" in r["advise"] else "advise-ok", r["advise"])),
            ]
            tag_names = []
            for t in r["tags"]:
                s = (t.get("t", "") if isinstance(t, dict) else str(t))
                s = s.lstrip("✔⚠").strip()
                if s and s != "无匹配":
                    tag_names.append(s)
            trs.append(
                '<tr onclick="openDetail(%d)" class="click-row" data-ex="%s" data-bd="%s" data-tb="%d"'
                ' data-rep="%d"'
                ' data-sig="%d" data-inpick="%d" data-code="%s" data-name="%s" data-py="%s"%s data-tags="%s">'
                % (i, r.get("exchange") or get_exchange(r["ts_code"]), r.get("board", ""),
                   0 if r["turnover_rate"] >= 5 else 1,
                   (rep_map.get(r["ts_code"], {}).get("k", 0) + 1), r["signal"],
                   1 if (r["total_mv"] > PICK_MV and r["turnover_rate"] > PICK_TOR
                         and r["close"] < PICK_PRICE) else 0,
                   r["ts_code"], r["name"].replace('"', "&quot;"),
                   r.get("py") or py_initials(r["name"]),
                   extra, "|".join(tag_names))
                + '<td class="rn" data-v="%d">%d</td>' % (i + 1, i + 1)
                + "".join("<td data-v='%s'>%s</td>" % (v, h) for v, h in cells)
                + "</tr>"
            )
        return "".join(trs)

    # ===== 综合精选：市值 > 50 亿 + 换手率 > 5% + 股价 < 10 元 =====
    PICK_MV, PICK_TOR, PICK_PRICE = 50.0, 5.0, 10.0
    picks = [(i, r) for i, r in enumerate(results)
             if r["total_mv"] > PICK_MV
             and r["turnover_rate"] > PICK_TOR
             and r["close"] < PICK_PRICE]
    picks.sort(key=lambda x: -x[1]["turnover_rate"])

    sections = []
    # ===== 全部信号：一张表平铺；所有卡片/标签筛选都在这张表上做行级过滤 =====
    all_pairs = sorted(list(enumerate(results)), key=lambda x: -x[1]["turnover_rate"])
    sections.append(
        '<div class="sec-block all-block" data-all="1">'
        '<div class="sec-title">全部突破信号 '
        '<span class="cnt">（%d 只，按换手率降序 · 点表头可排序）</span></div>%s</div>'
        % (len(results), TABLE_HEAD.replace("__ROWS__", rows_html(all_pairs)))
    )

    if not sections:
        sections.append('<div class="empty">本次扫描没有符合条件的突破信号</div>')

    # ===== 汇总统计 =====
    ex_cnt = {}
    bd_cnt = {}
    tor_cnt = [0, 0]
    sig_cnt = {1: 0, 2: 0}
    for r in results:
        ex = r.get("exchange") or get_exchange(r["ts_code"])
        ex_cnt[ex] = ex_cnt.get(ex, 0) + 1
        bd = str(r.get("board", ""))
        bd_cnt[bd] = bd_cnt.get(bd, 0) + 1
        tor_cnt[0 if r["turnover_rate"] >= 5 else 1] += 1
        sig_cnt[r["signal"]] = sig_cnt.get(r["signal"], 0) + 1

    def _bdcnt(key):
        return sum(v for k, v in bd_cnt.items() if k.startswith(key))

    def card(num, lbl, cls="", df=""):
        attr = (' data-f="%s" onclick="filterSections(this)"' % df) if df else ""
        return ('<div class="card"%s><div class="card-num %s">%s</div>'
                '<div class="card-lbl">%s</div></div>' % (attr, cls, num, lbl))

    cards = "".join([
        card(len(results), "命中信号 · 全部", "b", "all"),
        card(len(picks), "★ 综合精选 · 50亿/5%/10元", "gold", "pick"),
        card(len(rep_hits), "重复出现 · ≥2 次", "r", "rep"),
        card(ex_cnt.get("上交所", 0), "上交所", "", "ex:上交所"),
        card(ex_cnt.get("深交所", 0), "深交所", "", "ex:深交所"),
        card(ex_cnt.get("北交所", 0), "北交所", "", "ex:北交所"),
        card(_bdcnt("科创"), "科创板 · 688", "p", "bd:科创"),
        card(_bdcnt("创业"), "创业板 · 300", "g", "bd:创业"),
        card(tor_cnt[0], "换手率 ≥ 5%", "y", "tb:0"),
        card(tor_cnt[1], "换手率 &lt; 5%", "", "tb:1"),
        card(sig_cnt.get(1, 0), "20日突破", "p", "sig:1"),
        card(sig_cnt.get(2, 0), "55日突破", "g", "sig:2"),
    ])

    # ===== 重复出现提示面板 =====
    hi_cnt = sum(1 for x in rep_hits if x["t"] >= 5)
    mid_cnt = sum(1 for x in rep_hits if 3 <= x["t"] < 5)

    if rep_hits:
        body = []
        for x in rep_hits[:1200]:
            r = x["r"]
            pc = r["pct_chg"]
            pct_html = ('<span class="up">+%.2f%%</span>' % pc) if pc > 0 else (
                ('<span class="dn">%.2f%%</span>' % pc) if pc < 0 else "0.00%")
            ds_txt = " · ".join(d[5:] for d in x["ds"][:6]) + (" …" if len(x["ds"]) > 6 else "")
            gap_txt = (("上一交易日" if x["gap"] == 1 else ("%d 个交易日前" % x["gap"]))
                       if x["gap"] else "—")
            gap_v = x["gap"] if x["gap"] else 9999
            body.append(
                '<tr class="click-row-tr%s" onclick="openDetail(%d)">'
                '<td class="rep-n%s" data-v="%d">重%d</td>'
                '<td data-v="%s">%s</td><td data-v="%s">%s</td><td data-v="%s">%s</td>'
                '<td data-v="%.2f">%.2f%%</td><td data-v="%.2f">%.2f</td><td data-v="%.2f">%.2f</td>'
                '<td class="rep-ds">%s</td><td data-v="%d">%s</td>'
                '<td data-v="%.2f">%s</td><td data-v="%.2f">%.2f</td>'
                '<td data-v="%.2f"><span class="price-buy">%.2f</span></td>'
                '<td class="%s">%s</td></tr>'
                % (" hot" if x["t"] >= 5 else "", x["i"],
                   " s3" if 3 <= x["t"] < 5 else "", x["t"], x["t"],
                   r["ts_code"], r["ts_code"], r["name"], r["name"], r["board"], r["board"],
                   r["turnover_rate"], r["turnover_rate"], r["total_mv"], r["total_mv"],
                   r["amount_yi"], r["amount_yi"],
                   ds_txt, gap_v, gap_txt,
                   pc, pct_html, r["close"], r["close"],
                   r["p0"], r["p0"],
                   "advise-warn" if "谨慎" in r["advise"] else "advise-ok", r["advise"]))
        more = ("<div class='rep-note' style='font-size:11.5px;color:#8b98a8;margin-top:6px'>"
                "只列前 1200 只（共 %d 只），可点「重复出现」卡片在主表里继续筛。</div>" % len(rep_hits)
                ) if len(rep_hits) > 1200 else ""
        rep_panel = (
            '<div class="rep-panel" id="repPanel">'
            '<div class="rep-head rep-hot" onclick="toggleRep()">'
            '<span>⚠️ 重复出现提示（默认展开）</span><b>%d 只</b>'
            '<span class="cnt">次数 ≥ 2</span>'
            '<span class="note">近 %d 个交易日（%s ~ %s，不含今日）反复上榜　·　3–4 次 %d 只　·　≥5 次 %d 只</span>'
            '<span class="fold" id="repFold">收起明细 ▴</span></div>'
            '<div id="repBody" style="display:block">'
            '<div class="rep-tools">'
            '<span class="rt-lbl">按次数筛</span>'
            '<button class="rt-btn on" data-rt="0" onclick="repFilter(this,0)">全部 %d</button>'
            '<button class="rt-btn" data-rt="3" onclick="repFilter(this,3)">≥3 次 %d</button>'
            '<button class="rt-btn" data-rt="5" onclick="repFilter(this,5)">≥5 次 %d</button>'
            '<span class="rt-tip">点表头可排序（再点一次反向）</span>'
            '</div>'
            '<div class="rep-sort-hint">点表头排序：次数 / 代码 / 名称 / 板块 / 换手 / 市值 / 成交额 / 距上次 / 涨幅 / 现价 / 首仓价，'
            '再点一次反向。</div>'
            '<div class="rep-tbl-wrap"><table><thead><tr>'
            '<th onclick=\'sortCol(this,0)\'>次数</th>'
            '<th onclick=\'sortCol(this,1)\'>代码</th>'
            '<th onclick=\'sortCol(this,2)\'>名称</th>'
            '<th onclick=\'sortCol(this,3)\'>板块</th>'
            '<th onclick=\'sortCol(this,4)\'>换手%%</th>'
            '<th onclick=\'sortCol(this,5)\'>总市值(亿)</th>'
            '<th onclick=\'sortCol(this,6)\'>成交额(亿)</th>'
            '<th>历史上榜日（近 6 次）</th>'
            '<th onclick=\'sortCol(this,8)\'>距上次</th>'
            '<th onclick=\'sortCol(this,9)\'>今日涨幅</th>'
            '<th onclick=\'sortCol(this,10)\'>现价</th>'
            '<th onclick=\'sortCol(this,11)\'>首仓价</th>'
            '<th>今日建议</th>'
            '</tr></thead><tbody>%s</tbody></table></div>%s</div></div>'
            % (len(rep_hits), hist.get("days", 0), hist.get("from", "—"), hist.get("to", "—"),
               mid_cnt, hi_cnt,
               len(rep_hits), mid_cnt + hi_cnt, hi_cnt,
               "".join(body), more))
    else:
        rep_panel = ('<div class="rep-panel" id="repPanel"><div class="rep-head" onclick="toggleRep()">'
                     '<span>⚠️ 重复出现提示</span><b>0 只</b>'
                     '<span class="note">近 %d 个交易日的历史快照里，今日名单没有重复上榜的标的。</span></div></div>'
                     % hist.get("days", 0))

    pos_html = []
    if not pos_rows:
        pos_html.append('<tr><td colspan="6" class="empty">position.csv 里还没有持仓</td></tr>')
    else:
        for r in pos_rows:
            cls = "price-stop" if r["status"] == "离场预警" else "price-break"
            pos_html.append(
                '<tr><td>%s</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td>'
                '<td class="%s">%s</td></tr>'
                % (r["board"], r["ts_code"], r["name"], r["now_price"], r["exit_20line"], cls, r["status"])
            )

    html = (HTML_TEMPLATE
            .replace("__DATA_DATE__", data_date)
            .replace("__GEN_TIME__", datetime.now().strftime("%Y-%m-%d %H:%M:%S"))
            .replace("__SCANNED__", str(scanned))
            .replace("__COUNT__", str(len(results)))
            .replace("__RISK__", str(int(RISK_RATIO * 100)))
            .replace("__CAPITAL__", "{:,}".format(CAPITAL))
            .replace("__SUMMARY__", cards)
            .replace("__CARDS__", cards)
            .replace("__REP_PANEL__", rep_panel)
            .replace("__MOVE_PANEL__", move_panel())
            .replace("__HISTORY__", history_bar(data_date))
            .replace("__PLAN_CARDS__", plan_cards_html())
            .replace("__PLANS_JSON__", plans_json())
            .replace("__SECTIONS__", "".join(sections))
            .replace("__POS_ROWS__", "".join(pos_html))
            .replace("__RAW_DATA__", json.dumps(results, ensure_ascii=False))
            .replace("__HIST_DATA__", json.dumps(hist_href(hist), ensure_ascii=False)))

    out = os.path.join(output_dir(), out_name)
    with open(out, "w", encoding="utf-8") as f:
        f.write(html)
    print("✅ 看板已生成：%s" % out)
    print("   文件大小：%d 字节" % os.path.getsize(out))

    # 手机版：同一份内容另存一份，方便拷进手机或经局域网 /m 打开
    mob_path = None
    if out_name.endswith(".html") and not WEB:
        mob_name = out_name[:-5] + "_手机版.html"
        mob_path = os.path.join(output_dir(), mob_name)
        try:
            with open(mob_path, "w", encoding="utf-8") as f:
                f.write(html)
            print("   手机版：%s（%d 字节）" % (mob_path, os.path.getsize(mob_path)))
        except Exception as e:
            print("   [warn] 手机版写入失败：%s" % e)

    # 关键：每小时计划任务直接跑本脚本，必须在这里注入增强，否则 V3-V7 每次被冲掉
    try:
        import importlib.util
        inj = None
        for cand in (
            os.path.join(os.path.expanduser("~"), "Desktop", "inject_enhance.py"),
            os.path.join(os.path.dirname(os.path.abspath(__file__)), "inject_enhance.py"),
        ):
            if os.path.exists(cand):
                spec = importlib.util.spec_from_file_location("_turtle_inject", cand)
                inj = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(inj)
                break
        if inj:
            inj.inject_all(out, force=True)
            print("   增强已注入（桌面版 V3-V6）")
            if mob_path and os.path.exists(mob_path):
                inj.inject_mobile(mob_path, force=True)
                print("   增强已注入（手机版 V3-V7 移动端适配）")
        else:
            print("   [warn] 未找到 inject_enhance.py，本次生成未含增强工具条")
    except Exception as e:
        print("   [warn] 增强注入失败：%s" % e)
    return out


def _install_log():
    """后台静默运行时（pythonw）把输出同时写进 run.log"""
    log_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "run.log")
    try:
        f = open(log_path, "a", encoding="utf-8")
    except Exception:
        return
    f.write("\n=== %s ===\n" % datetime.now().strftime("%Y-%m-%d %H:%M:%S"))
    try:
        f.flush()
    except Exception:
        pass

    class Tee(object):
        def __init__(self, s, fh):
            self.s = s
            self.f = fh

        def write(self, x):
            try:
                self.f.write(x)
            except Exception:
                pass
            if self.s is not None:
                try:
                    self.s.write(x)
                except Exception:
                    pass

        def flush(self):
            try:
                self.f.flush()
            except Exception:
                pass

    sys.stdout = Tee(sys.stdout, f)
    sys.stderr = Tee(sys.stderr, f)


def main():
    _install_log()
    t0 = time.time()
    test_mode = "--test" in sys.argv
    half_mode = "--half" in sys.argv

    print("=" * 66)
    print("海龟 10/55 突破扫描器 · 新浪数据源（免费、零依赖、无需 token）")
    print("=" * 66)

    print("\n[1/4] 获取全市场股票列表（新浪）……")
    rows = fetch_stock_list()
    items = []
    seen = set()
    for r in rows:
        code = str(r.get("code") or "").strip()
        symbol = str(r.get("symbol") or "").strip().lower()
        if not code or symbol in seen:
            continue
        b = get_board(code)
        if b not in ALLOW_BOARD:
            continue
        seen.add(symbol)
        price = safe_float(r.get("trade"), 0)
        nmc_wan = safe_float(r.get("nmc"), 0)   # 流通市值（万元）
        mktcap_wan = safe_float(r.get("mktcap"), 0)
        float_shares = (nmc_wan * 10000.0 / price) if price > 0 else 0.0
        items.append({
            "code": code,
            "symbol": symbol,
            "name": str(r.get("name") or code),
            "mv": mktcap_wan / 10000.0,
            "float_mv": nmc_wan / 10000.0,
            "float_shares": float_shares,
            "board": b,
            "o": safe_float(r.get("open"), 0),
            "h": safe_float(r.get("high"), 0),
            "l": safe_float(r.get("low"), 0),
            "c": price,
            "v": safe_float(r.get("volume"), 0),
        })

    print("      全市场 %d 只，可扫描 %d 只" % (len(rows), len(items)))
    if not items:
        print("❌ 列表为空，检查网络是否能访问 vip.stock.finance.sina.com.cn")
        sys.exit(1)

    if test_mode:
        items = items[:30]
        print("      试跑模式：只扫描前 %d 只" % len(items))
    elif half_mode:
        items = items[: len(items) // 2]
        print("      半量模式：扫描 %d 只" % len(items))

    cache = load_bars_cache()
    today = market_quote_date() if HIST_MODE else ""
    if HIST_MODE:
        print("      增量模式：历史K线缓存 %d 只，当日行情日 %s" % (len(cache), today or "未知"))
        if not today:
            print("      [warn] 取不到当日行情日期，本次只做缓存内历史扫描")

    def bars_with_today(it):
        bars = list(cache.get(it["symbol"]) or [])
        if not bars:
            return None
        if today and it["c"] > 0 and it["v"] > 0:
            row = [today, it["o"], it["h"], it["l"], it["c"], it["v"]]
            if bars[-1][0] == today:
                bars[-1] = row
            elif bars[-1][0] < today:
                bars.append(row)
            cache[it["symbol"]] = bars[-KLINE_LEN:]
        return bars

    def worker(it):
        if HIST_MODE:
            bars = bars_with_today(it)
            arr = bars_to_arr(bars) if bars else None
            if arr:
                mv = collect_move(it, arr, it["float_shares"])
                if mv:
                    MOVE_ROWS.append(mv)
            return it, arr
        try:
            time.sleep(0.1)
            arr = fetch_kline(it["symbol"])
            if arr:
                try:
                    cache[it["symbol"]] = [
                        [str(b.get("day")), float(b.get("open") or 0), float(b.get("high") or 0),
                         float(b.get("low") or 0), float(b.get("close") or 0),
                         float(b.get("volume") or 0)] for b in arr][-KLINE_LEN:]
                except Exception:
                    pass
                mv = collect_move(it, arr, it["float_shares"])
                if mv:
                    MOVE_ROWS.append(mv)
            return it, arr
        except Exception:
            return it, None

    if HIST_MODE:
        print("\n[2/4] 扫描（增量模式，无历史缓存的不扫）……")
    else:
        print("\n[2/4] 并发拉取日 K（%d 线程）……" % WORKERS)
    results = []
    scanned = 0
    failed = 0
    done = 0

    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        futures = [ex.submit(worker, it) for it in items]
        for fut in as_completed(futures):
            done += 1
            try:
                it, arr = fut.result()
            except Exception:
                failed += 1
                continue
            if not arr:
                failed += 1
            else:
                scanned += 1
                r = analyze(it["code"], it["name"], it["mv"], arr, it["float_shares"], it["float_mv"])
                if r:
                    results.append(r)
            if done % 300 == 0 or done == len(items):
                print("  进度 %d/%d  成功 %d  失败 %d  命中 %d"
                      % (done, len(items), scanned, failed, len(results)))

    save_bars_cache(cache)
    print("      历史缓存已更新：%d 只" % len(cache))

    print("\n[3/4] 汇总结果……")
    results.sort(key=lambda r: (r["board"], -r["amount_yi"]))
    data_date = max([r["trade_date"] for r in results]) if results else datetime.now().strftime("%Y-%m-%d")
    print("      实际扫描 %d 只，命中信号 %d 只（失败 %d）" % (scanned, len(results), failed))
    for r in results[:8]:
        print("      · %s %s  收 %.2f  %s  ATR %.3f"
              % (r["ts_code"], r["name"], r["close"], r["signal_text"], r["atr"]))

    print("\n[4/4] 生成看板……")
    print("      补拉长周期K线（400 根，用于 5/10/20/55/360 日均线图）……")
    enrich_kline(results)
    enrich_fund(results)
    out_name = (os.path.join(os.path.dirname(os.path.abspath(__file__)), "_test_preview.html")
                if test_mode else OUT_NAME)
    out = build_html(results, [], data_date, scanned, out_name)

    # 顺带生成交易模拟游戏（复用同一批信号；失败不影响看板本身）
    try:
        import game_turtle
        game_turtle.generate(results, data_date, scanned)
    except Exception as e:
        print("   [warn] 交易模拟游戏生成失败：%s" % e)

    if not test_mode:
        dst = save_history(out, data_date)
        if dst:
            print("   当日存档：%s" % dst)

    if results:
        suffix = "_test" if test_mode else ""
        csv_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "turtle_%s%s.csv" % (data_date.replace("-", ""), suffix))
        with open(csv_path, "w", encoding="utf-8-sig", newline="") as f:
            w = csv.writer(f)
            keys = [k for k in results[0].keys()
                    if k not in ("dates", "closes", "opens", "highs", "lows", "vols", "fund")]
            w.writerow(keys)
            for r in results:
                w.writerow([r[k] for k in keys])
        print("   快照已存：%s" % csv_path)
        snap_path = save_snap(results, data_date)
        if snap_path:
            print("   云端快照：%s" % snap_path)

    print("\n完成，耗时 %.1f 秒" % (time.time() - t0))
    print("双击打开：" + out)


if __name__ == "__main__":
    main()
