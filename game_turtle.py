# -*- coding: utf-8 -*-
"""
海龟突破 · 交易模拟盘（单文件 HTML 生成器）

复用 main_turtle.py 的全市场扫描 / analyze 口径，把命中的突破信号精简后内嵌进一个
纯前端单文件 HTML 游戏：虚拟资金、首仓 / 分批加仓 / 止损离场 / 战绩存档（localStorage）。

- 被 main_turtle.py 在每次扫描完成后调用：game_turtle.generate(results, data_date, scanned)
- 也可独立试跑：D:\\python.exe game_turtle.py --test

数据更新口径：每次定时扫描重新跑本脚本 → 重写游戏 HTML，信号池自动替换为最新一批；
玩家战绩保存在浏览器 localStorage，跨更新不清空。
"""

import os
import sys
import json
import time
import importlib.util
from concurrent.futures import ThreadPoolExecutor, as_completed

# 复用同目录 main_turtle 的扫描函数与常量
_HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("main_turtle", os.path.join(_HERE, "main_turtle.py"))
mt = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(mt)

GAME_NAME = "海龟突破交易模拟游戏.html"

# 游戏内嵌的精简字段（剔除 400 根 K 线数组与基本面，控制单文件体积）
SLIM_KEYS = [
    "ts_code", "name", "board", "exchange", "trade_date", "close", "pct_chg",
    "atr", "amount_yi", "turnover_rate", "turn5_mean", "total_mv", "float_mv",
    "p0", "p1", "p2", "p3", "u0", "u1", "u2", "u3",
    "stop_price", "full_stop", "signal", "signal_text", "advise", "score",
    "h10", "h55",
]


def slim(r):
    out = {k: r.get(k) for k in SLIM_KEYS}
    tags = []
    for t in r.get("tags", []):
        if isinstance(t, dict):
            tags.append({"t": t.get("t", ""), "k": t.get("k", "none")})
        else:
            tags.append({"t": str(t), "k": "good"})
    out["tags"] = tags
    return out


def generate(results, data_date, scanned, out_name=GAME_NAME):
    """由扫描结果生成单文件游戏 HTML，输出到桌面（本机）或脚本目录 web/（无 GUI 环境）。"""
    pool = [slim(r) for r in results]
    html = (GAME_TEMPLATE
            .replace("__DATA_DATE__", str(data_date))
            .replace("__GEN_TIME__", mt.datetime.now().strftime("%Y-%m-%d %H:%M:%S"))
            .replace("__SCANNED__", str(scanned))
            .replace("__COUNT__", str(len(pool)))
            .replace("__CAPITAL__", "{:,}".format(mt.CAPITAL))
            .replace("__CAPITAL_NUM__", str(mt.CAPITAL))
            .replace("__RAW_DATA__", json.dumps(pool, ensure_ascii=False)))

    out_dir = mt.output_dir()
    os.makedirs(out_dir, exist_ok=True)
    out = os.path.join(out_dir, out_name)
    with open(out, "w", encoding="utf-8") as f:
        f.write(html)
    print("🎮 游戏已生成：%s（%d 字节，信号 %d 只）" % (out, os.path.getsize(out), len(pool)))
    return out


def _scan(test_mode=False):
    """独立试跑用：复刻 main_turtle.main 的收集流程，返回 (results, data_date, scanned)。"""
    rows = mt.fetch_stock_list()
    items, seen = [], set()
    for r in rows:
        code = str(r.get("code") or "").strip()
        symbol = str(r.get("symbol") or "").strip().lower()
        if not code or symbol in seen:
            continue
        b = mt.get_board(code)
        if b not in mt.ALLOW_BOARD:
            continue
        seen.add(symbol)
        price = mt.safe_float(r.get("trade"), 0)
        nmc_wan = mt.safe_float(r.get("nmc"), 0)
        mktcap_wan = mt.safe_float(r.get("mktcap"), 0)
        float_shares = (nmc_wan * 10000.0 / price) if price > 0 else 0.0
        items.append({"code": code, "symbol": symbol, "name": str(r.get("name") or code),
                      "mv": mktcap_wan / 10000.0, "float_mv": nmc_wan / 10000.0,
                      "float_shares": float_shares, "board": b})
    if test_mode:
        items = items[:30]

    results, scanned, failed, done = [], 0, 0, 0

    def worker(it):
        try:
            time.sleep(0.1)
            return it, mt.fetch_kline(it["symbol"])
        except Exception:
            return it, None

    with ThreadPoolExecutor(max_workers=mt.WORKERS) as ex:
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
                r = mt.analyze(it["code"], it["name"], it["mv"], arr, it["float_shares"], it["float_mv"])
                if r:
                    results.append(r)
            if done % 100 == 0 or done == len(items):
                print("  进度 %d/%d 成功 %d 失败 %d 命中 %d" % (done, len(items), scanned, failed, len(results)))

    results.sort(key=lambda r: (r["board"], -r["amount_yi"]))
    data_date = max([r["trade_date"] for r in results]) if results else mt.datetime.now().strftime("%Y-%m-%d")
    return results, data_date, scanned


def main():
    test_mode = "--test" in sys.argv
    t0 = time.time()
    print("=" * 60)
    print("海龟突破 · 交易模拟盘生成器（独立模式）")
    print("=" * 60)
    results, data_date, scanned = _scan(test_mode)
    print("命中 %d 只，数据日期 %s" % (len(results), data_date))
    if test_mode:
        out = os.path.join(_HERE, "_test_game.html")
        generate(results, data_date, scanned, out_name=os.path.basename(out))
    else:
        generate(results, data_date, scanned)
    print("完成，耗时 %.1f 秒" % (time.time() - t0))


GAME_TEMPLATE = r"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>海龟突破 · 交易模拟盘</title>
<style>
* {box-sizing:border-box;margin:0;padding:0;font-family:"Microsoft YaHei","PingFang SC",system-ui,sans-serif;}
body {background:#070c14;background-image:radial-gradient(1200px 600px at 12% -8%, #14304f55, transparent 62%),radial-gradient(900px 520px at 92% -4%, #2a1b3d44, transparent 58%);background-repeat:no-repeat;color:#e8f0fb;padding:22px 26px 70px;font-size:14px;}
.hero {display:flex;justify-content:space-between;align-items:flex-start;gap:22px;padding:22px 26px;margin-bottom:16px;background:linear-gradient(135deg,#122035,#0e1826 62%,#0b1420);border:1px solid #1f3550;border-radius:16px;box-shadow:0 10px 30px #00000066;flex-wrap:wrap;}
.hero h1 {font-size:23px;color:#f2f7ff;letter-spacing:.5px;margin-bottom:8px;font-weight:700;}
.hero h1 em {font-style:normal;color:#6ec1ff;}
.hero-sub {font-size:13px;color:#8fa6c4;line-height:1.9;}
.hero-sub b {color:#89f2c2;font-weight:600;}
.hero-time {font-size:12px;color:#7288a7;text-align:right;line-height:1.9;white-space:nowrap;padding-top:4px;}
.cards {display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:12px;margin-bottom:16px;}
.card {background:linear-gradient(160deg,#132033,#101a29);border:1px solid #1f3550;border-radius:12px;padding:15px 17px;}
.card-num {font-size:25px;font-weight:700;color:#eaf3ff;line-height:1.2;letter-spacing:.5px;}
.card-num.g {color:#4ade80;} .card-num.r {color:#ff8a8a;} .card-num.b {color:#6ec1ff;}
.card-num.y {color:#ffd166;} .card-num.p {color:#c77dff;}
.card-lbl {font-size:12px;color:#7d93b0;margin-top:5px;letter-spacing:.6px;}
.tabs {margin:6px 0 16px;display:flex;gap:9px;flex-wrap:wrap;}
.tab {padding:10px 20px;background:#0e1826;color:#8fa6c4;border:1px solid #1d2f47;border-radius:9px;cursor:pointer;font-size:13px;transition:.15s;}
.tab:hover {border-color:#2f5a86;color:#dbe9fb;}
.tab-on {background:linear-gradient(160deg,#1e3a5b,#16304c);color:#fff;border-color:#3f8be0;}
.toolbar {display:flex;align-items:center;gap:12px;margin:0 0 14px;padding:10px 16px;background:#0f2338;border:1px solid #1e3f60;border-radius:10px;font-size:13px;color:#9fc6ea;flex-wrap:wrap;}
.kw-box {background:#0f1c2c;color:#e6edf7;border:1px solid #24405f;border-radius:8px;padding:6px 11px;font-size:13px;width:220px;outline:none;}
.kw-box:focus {border-color:#3a6fa3;box-shadow:0 0 0 2px rgba(58,111,163,.18);}
select.scheme-sel {background:#132239;color:#c3d6ee;border:1px solid #24405f;border-radius:8px;padding:6px 10px;font-size:12.5px;}
.btn {background:#1b3552;color:#cfe4ff;border:1px solid #2b5687;border-radius:8px;padding:6px 13px;cursor:pointer;font-size:12.5px;transition:.15s;}
.btn:hover {background:#24456a;color:#fff;}
.btn-buy {background:#123727;color:#5ee693;border-color:#1e5a3d;}
.btn-buy:hover {background:#174a34;}
.btn-add {background:#1b3552;color:#6ec1ff;border-color:#2b5687;}
.btn-stop {background:#301416;color:#ff8a8a;border-color:#5a2226;}
.btn-stop:hover {background:#451c1f;}
.btn-plain {background:#16283f;color:#b9d0f2;border-color:#24405f;}
.btn-danger {background:#2a1416;color:#ff9b9b;border-color:#5a2226;}
table {border-collapse:separate;border-spacing:0;width:100%;margin:6px 0 20px;font-size:13px;background:#0d1725;border:1px solid #1d2f47;border-radius:10px;overflow:hidden;}
th,td {padding:9px 11px;white-space:nowrap;text-align:left;}
thead th {background:linear-gradient(180deg,#1b2e47,#152437);color:#a9c4e8;font-weight:600;font-size:12.5px;border-bottom:1px solid #24405f;}
tbody td {border-bottom:1px solid #16243a;}
tbody tr:last-child td {border-bottom:none;}
tbody tr:nth-child(even) {background:#0f1a2b;}
tbody tr:hover {background:#16283f;}
td.rn {text-align:right;color:#5f7d9e;font-variant-numeric:tabular-nums;font-size:12.5px;}
.up {color:#ff7b7b;font-weight:600;} .dn {color:#4ade80;font-weight:600;}
.tag-good {color:#5ee693;background:#0e2a1d;border-color:#1c4d33;}
.tag-bad {color:#ff8a8a;background:#301416;border-color:#5a2226;}
.tag-none {color:#9aa8b8;background:#161f2b;border-color:#26313f;}
.tag-good,.tag-bad,.tag-none {display:inline-block;padding:2px 9px;margin:2px 3px;border-radius:999px;font-size:11.5px;border:1px solid transparent;white-space:nowrap;}
.signal-badge {display:inline-block;background:#123727;color:#5ee693;padding:3px 10px;border-radius:999px;font-weight:600;font-size:11.5px;border:1px solid #1e5a3d;}
.signal-badge.s1 {background:#2a1b3d;color:#c77dff;border-color:#4a2f63;}
.empty {color:#7d93b0;padding:26px;text-align:center;}
.warn-bar {background:#241d0d;color:#e8d5a2;padding:12px 16px;border-radius:10px;margin:0 0 14px;font-size:12.5px;line-height:1.85;border:1px solid #3a3116;border-left:3px solid #c9a227;}
.help {background:#0e1826;border:1px solid #1d2f47;border-radius:10px;padding:14px 18px;margin:0 0 16px;font-size:12.5px;color:#8fa6c4;line-height:2;}
.help b {color:#c9d8f0;}
.pos-warn {color:#ff8a8a;font-weight:700;}
.mono {font-variant-numeric:tabular-nums;}
.right {margin-left:auto;}
.hidden {display:none;}
</style>
</head>
<body>

<div class="hero">
  <div>
    <h1>海龟突破 · <em>交易模拟盘</em></h1>
    <div class="hero-sub">
      虚拟起始资金 <b>__CAPITAL__ 元</b> · 沿用海龟 20/55 日突破信号，首仓 + 三档加仓 + 2N 止损 · 战绩存本机浏览器<br>
      数据日期 <b>__DATA_DATE__</b> · 本次扫描 <b>__SCANNED__</b> 只，命中信号 <b>__COUNT__</b> 只
    </div>
  </div>
  <div class="hero-time">
    生成时间：__GEN_TIME__<br>
    定时扫描后信号池自动更新<br>（本机战绩保留，不清空）
  </div>
</div>

<div class="warn-bar">
  本盘为<b>虚拟交易模拟</b>，不构成投资建议；价格基于扫描当日收盘快照，离场需手动执行。跌破止损价会高亮预警，请按海龟纪律及时止损。
</div>

<div class="cards">
  <div class="card"><div class="card-num b" id="st-asset">--</div><div class="card-lbl">总资产（现金 + 持仓市值）</div></div>
  <div class="card"><div class="card-num" id="st-cash">--</div><div class="card-lbl">可用现金</div></div>
  <div class="card"><div class="card-num y" id="st-float">--</div><div class="card-lbl">持仓浮动盈亏</div></div>
  <div class="card"><div class="card-num g" id="st-real">--</div><div class="card-lbl">累计已实现盈亏</div></div>
  <div class="card"><div class="card-num p" id="st-win">--</div><div class="card-lbl">胜率（平仓笔数）</div></div>
</div>

<div class="tabs">
  <div class="tab tab-on" data-tab="pool" onclick="switchTab('pool')">信号池</div>
  <div class="tab" data-tab="pos" onclick="switchTab('pos')">当前持仓 <span id="pos-count"></span></div>
  <div class="tab" data-tab="trades" onclick="switchTab('trades')">战绩记录</div>
  <div class="tab" data-tab="help" onclick="switchTab('help')">规则说明</div>
</div>

<div class="toolbar" id="pool-bar">
  <span>搜索</span>
  <input class="kw-box" id="kw" placeholder="代码 / 名称" oninput="renderPool()">
  <span>信号</span>
  <select class="scheme-sel" id="f-sig" onchange="renderPool()">
    <option value="">全部</option>
    <option value="1">系统1 · 20日突破</option>
    <option value="2">系统2 · 55日突破</option>
  </select>
  <span>板块</span>
  <select class="scheme-sel" id="f-ex" onchange="renderPool()">
    <option value="">全部</option>
    <option>上证主板</option><option>深证主板</option><option>创业板</option><option>科创板</option><option>北交所</option>
  </select>
  <span class="right"></span>
  <button class="btn btn-danger" onclick="resetAll()">重置战绩</button>
</div>

<div id="tab-pool">
  <table>
    <thead><tr>
      <th>代码</th><th>名称</th><th>板块</th><th>信号</th><th class="rn">现价</th><th class="rn">涨幅</th>
      <th class="rn">ATR</th><th class="rn">首仓价</th><th class="rn">加仓1</th><th class="rn">加仓2</th><th class="rn">加仓3</th>
      <th class="rn">首仓止损</th><th class="rn">加满止损</th><th>建议</th><th>操作</th>
    </tr></thead>
    <tbody id="pool-body"></tbody>
  </table>
</div>

<div id="tab-pos" class="hidden">
  <table>
    <thead><tr>
      <th>代码</th><th>名称</th><th>信号</th><th class="rn">持仓股数</th><th class="rn">成本均价</th><th class="rn">现价</th>
      <th class="rn">市值</th><th class="rn">浮动盈亏</th><th class="rn">收益率</th><th class="rn">止损价</th><th>操作</th>
    </tr></thead>
    <tbody id="pos-body"></tbody>
  </table>
</div>

<div id="tab-trades" class="hidden">
  <table>
    <thead><tr>
      <th>代码</th><th>名称</th><th class="rn">买入价</th><th class="rn">卖出价</th><th class="rn">股数</th>
      <th class="rn">盈亏</th><th class="rn">收益率</th><th>离场原因</th><th>买入日期</th><th>卖出日期</th>
    </tr></thead>
    <tbody id="trades-body"></tbody>
  </table>
</div>

<div id="tab-help" class="hidden">
  <div class="help">
    <b>一、信号来源</b>：全市场扫描当日创 20 日 / 55 日新高的标的，沿用海龟法则口径；ATR 为 20 日真实波幅均值。<br>
    <b>二、建仓</b>：【首仓买入】按首仓价 p0 成交一个 Unit（u0 股）；每上涨 0.5×ATR 可加仓一档（p1/p2/p3，各 u_i 股），最多四档。<br>
    <b>三、止损</b>：首仓跌破「首仓止损」= p0 − 2N 预警；加满后整仓止损 = 最后一档 − 2N（加满止损）。模拟盘不会自动平仓，请手动执行纪律离场。<br>
    <b>四、结算</b>：手动卖出后按现价与成本均价结算盈亏，记入战绩；胜率 = 盈利笔数 / 已平仓笔数。<br>
    <b>五、存档</b>：现金、持仓、战绩保存在本机浏览器 localStorage；每次扫描更新只替换信号池，不清空你的历史战绩。换浏览器或清缓存会丢失。<br>
    <b>六、免责</b>：纯练习用途，虚拟资金，不代表真实收益；股市有风险，入市需谨慎。
  </div>
</div>

<script>
var INIT_CAPITAL = __CAPITAL_NUM__;
var POOL = __RAW_DATA__;
var BY = {};
POOL.forEach(function(p){ BY[p.ts_code] = p; });
var KEY = "turtle_game_v1";

function fresh(){ return {cash: INIT_CAPITAL, positions: {}, trades: [], init: INIT_CAPITAL}; }
function load(){
  try{ var s = JSON.parse(localStorage.getItem(KEY)); if(s && typeof s.cash === "number") return s; }catch(e){}
  return fresh();
}
var store = load();
function save(){ localStorage.setItem(KEY, JSON.stringify(store)); }

function fmt(n, d){ if(d===undefined) d=2; return (Math.round(n*Math.pow(10,d))/Math.pow(10,d)).toLocaleString("zh-CN",{minimumFractionDigits:d,maximumFractionDigits:d}); }
function pct(n){ return (n>=0?"+":"") + fmt(n) + "%"; }
function cls(n){ return n>0?"up":(n<0?"dn":""); }

function lastClose(pos){ var p=BY[pos.code]; return p ? p.close : (pos.close||pos.avg); }

function stats(){
  var mv=0, fl=0;
  Object.keys(store.positions).forEach(function(c){
    var pos=store.positions[c], px=lastClose(pos), v=pos.shares*px;
    mv+=v; fl+=(px-pos.avg)*pos.shares;
  });
  var realized=store.trades.reduce(function(a,t){return a+t.profit;},0);
  var wins=store.trades.filter(function(t){return t.profit>0;}).length;
  var wr=store.trades.length? (wins/store.trades.length*100):0;
  return {asset:store.cash+mv, mv:mv, float:fl, realized:realized, wr:wr, wins:wins, closed:store.trades.length};
}

function renderStats(){
  var s=stats();
  document.getElementById("st-asset").textContent=fmt(s.asset,0);
  document.getElementById("st-cash").textContent=fmt(store.cash,0);
  var f=document.getElementById("st-float"); f.textContent=(s.float>=0?"+":"")+fmt(s.float,0); f.className="card-num "+(s.float>=0?"g":"r");
  var r=document.getElementById("st-real"); r.textContent=(s.realized>=0?"+":"")+fmt(s.realized,0); r.className="card-num "+(s.realized>=0?"g":"r");
  document.getElementById("st-win").textContent=s.closed? fmt(s.wr,1)+"%（"+s.wins+"/"+s.closed+"）":"--";
  document.getElementById("pos-count").textContent=Object.keys(store.positions).length? "（"+Object.keys(store.positions).length+"）":"";
}

function tagHtml(tags){
  return tags.map(function(t){ return '<span class="tag-'+t.k+'">'+t.t+'</span>'; }).join("");
}

function renderPool(){
  var kw=(document.getElementById("kw").value||"").trim().toLowerCase();
  var fsig=document.getElementById("f-sig").value;
  var fex=document.getElementById("f-ex").value;
  var rows=POOL.filter(function(p){
    if(fsig && String(p.signal)!==fsig) return false;
    if(fex && p.board!==fex) return false;
    if(kw && (p.ts_code.toLowerCase().indexOf(kw)<0 && p.name.toLowerCase().indexOf(kw)<0)) return false;
    return true;
  });
  var body=document.getElementById("pool-body");
  if(!rows.length){ body.innerHTML='<tr><td colspan="15" class="empty">当前筛选下没有信号</td></tr>'; return; }
  body.innerHTML=rows.map(function(p,i){
    var held=store.positions[p.ts_code];
    var op;
    if(held){
      var lotTxt=held.next_lot>3?"已加满":"加仓"+held.next_lot;
      op='<button class="btn btn-add" onclick="addLot(\''+p.ts_code+'\')">'+lotTxt+'</button> '+
         '<button class="btn btn-stop" onclick="sell(\''+p.ts_code+'\',\'止损离场\')">止损</button> '+
         '<button class="btn btn-plain" onclick="sell(\''+p.ts_code+'\',\'手动卖出\')">卖出</button>';
    }else{
      op='<button class="btn btn-buy" onclick="buyFirst(\''+p.ts_code+'\')">首仓买入</button>';
    }
    var pc=p.pct_chg;
    var pctHtml=pc>0?'<span class="up">+'+fmt(pc)+'%</span>':(pc<0?'<span class="dn">'+fmt(pc)+'%</span>':'0.00%');
    var sigCls=p.signal===2?"":"s1";
    return '<tr>'+
      '<td class="mono">'+p.ts_code+'</td><td>'+p.name+'</td><td>'+p.board+'</td>'+
      '<td><span class="signal-badge '+sigCls+'">'+p.signal_text+'</span></td>'+
      '<td class="rn mono">'+fmt(p.close)+'</td><td class="rn">'+pctHtml+'</td>'+
      '<td class="rn mono">'+fmt(p.atr,3)+'</td>'+
      '<td class="rn mono">'+fmt(p.p0)+'</td><td class="rn mono">'+fmt(p.p1)+'</td>'+
      '<td class="rn mono">'+fmt(p.p2)+'</td><td class="rn mono">'+fmt(p.p3)+'</td>'+
      '<td class="rn mono" style="color:#ff8a8a">'+fmt(p.stop_price)+'</td>'+
      '<td class="rn mono" style="color:#ff8a8a">'+fmt(p.full_stop)+'</td>'+
      '<td style="max-width:180px;white-space:normal;color:#9fb6d4">'+p.advise+'<br>'+tagHtml(p.tags)+'</td>'+
      '<td>'+op+'</td></tr>';
  }).join("");
}

function renderPos(){
  var body=document.getElementById("pos-body");
  var codes=Object.keys(store.positions);
  if(!codes.length){ body.innerHTML='<tr><td colspan="11" class="empty">当前没有持仓，去信号池建仓</td></tr>'; return; }
  body.innerHTML=codes.map(function(c){
    var pos=store.positions[c], p=BY[c], px=lastClose(pos);
    var mv=pos.shares*px, profit=(px-pos.avg)*pos.shares, ret=pos.avg>0? profit/(pos.avg*pos.shares)*100:0;
    var warn = px<=pos.stop_price ? '<span class="pos-warn">⚠ 已触首仓止损</span>' : (px<=pos.full_stop?'<span class="pos-warn">⚠ 逼近加满止损</span>':'');
    var op='<button class="btn btn-add" onclick="addLot(\''+c+'\')">'+(pos.next_lot>3?"已加满":"加仓"+pos.next_lot)+'</button> '+
           '<button class="btn btn-stop" onclick="sell(\''+c+'\',\'止损离场\')">止损</button> '+
           '<button class="btn btn-plain" onclick="sell(\''+c+'\',\'手动卖出\')">卖出</button>';
    return '<tr>'+
      '<td class="mono">'+pos.code+'</td><td>'+pos.name+'</td>'+
      '<td><span class="signal-badge">'+pos.signal_text+'</span></td>'+
      '<td class="rn mono">'+pos.shares+'</td><td class="rn mono">'+fmt(pos.avg)+'</td>'+
      '<td class="rn mono">'+fmt(px)+'</td><td class="rn mono">'+fmt(mv,0)+'</td>'+
      '<td class="rn '+cls(profit)+'">'+(profit>=0?"+":"")+fmt(profit,0)+'</td>'+
      '<td class="rn '+cls(ret)+'">'+pct(ret)+'</td>'+
      '<td class="rn mono" style="color:#ff8a8a">'+fmt(pos.stop_price)+' '+warn+'</td>'+
      '<td>'+op+'</td></tr>';
  }).join("");
}

function renderTrades(){
  var body=document.getElementById("trades-body");
  if(!store.trades.length){ body.innerHTML='<tr><td colspan="10" class="empty">还没有已平仓记录</td></tr>'; return; }
  body.innerHTML=store.trades.map(function(t){
    return '<tr>'+
      '<td class="mono">'+t.code+'</td><td>'+t.name+'</td>'+
      '<td class="rn mono">'+fmt(t.avg_price)+'</td><td class="rn mono">'+fmt(t.exit_price)+'</td>'+
      '<td class="rn mono">'+t.shares+'</td>'+
      '<td class="rn '+cls(t.profit)+'">'+(t.profit>=0?"+":"")+fmt(t.profit,0)+'</td>'+
      '<td class="rn '+cls(t.ret)+'">'+pct(t.ret)+'</td>'+
      '<td>'+t.reason+'</td><td class="mono">'+t.open_date+'</td><td class="mono">'+t.close_date+'</td></tr>';
  }).join("");
}

function buyFirst(code){
  var p=BY[code]; if(!p) return;
  if(store.positions[code]){ alert("已持有该标的，请直接加仓"); return; }
  var shares=p.u0, price=p.p0, cost=shares*price;
  if(cost>store.cash){ alert("可用现金不足，无法买入首仓（需 "+fmt(cost,0)+" 元）"); return; }
  store.cash-=cost;
  store.positions[code]={code:code,name:p.name,board:p.board,signal:p.signal,signal_text:p.signal_text,
    close:p.close, lots:[{price:price,shares:shares}], avg:price, shares:shares,
    stop:p.stop_price, full_stop:p.full_stop, atr:p.atr, open_date:p.trade_date, next_lot:1};
  save(); renderAll();
}

function addLot(code){
  var pos=store.positions[code], p=BY[code];
  if(!pos){ alert("请先买入首仓"); return; }
  if(!p){ alert("该标的已不在最新信号池，无法按新档位加仓"); return; }
  var idx=pos.next_lot;
  if(idx>3){ alert("四档已加满"); return; }
  var price=p["p"+idx], shares=p["u"+idx], cost=shares*price;
  if(cost>store.cash){ alert("可用现金不足，无法加仓（需 "+fmt(cost,0)+" 元）"); return; }
  store.cash-=cost;
  pos.lots.push({price:price,shares:shares});
  pos.avg=(pos.avg*pos.shares+price*shares)/(pos.shares+shares);
  pos.shares+=shares;
  pos.full_stop=p.full_stop; pos.stop=p.stop_price; pos.close=p.close;
  pos.next_lot=idx+1;
  save(); renderAll();
}

function sell(code, reason){
  var pos=store.positions[code]; if(!pos) return;
  var px=lastClose(pos);
  var proceeds=pos.shares*px, profit=(px-pos.avg)*pos.shares;
  var ret=pos.avg>0? profit/(pos.avg*pos.shares)*100:0;
  store.cash+=proceeds;
  store.trades.unshift({code:pos.code,name:pos.name,avg_price:pos.avg,exit_price:px,shares:pos.shares,
    profit:Math.round(profit),ret:Math.round(ret*100)/100,reason:reason,
    open_date:pos.open_date,close_date:"__DATA_DATE__"});
  delete store.positions[code];
  save(); renderAll();
}

function resetAll(){
  if(!confirm("确定清空全部现金、持仓与战绩？此操作不可恢复。")) return;
  localStorage.removeItem(KEY); store=fresh(); save(); renderAll();
}

function switchTab(t){
  document.querySelectorAll(".tab").forEach(function(el){ el.classList.toggle("tab-on", el.dataset.tab===t); });
  ["pool","pos","trades","help"].forEach(function(k){
    document.getElementById("tab-"+k).classList.toggle("hidden", k!==t);
  });
  document.getElementById("pool-bar").classList.toggle("hidden", t!=="pool");
}

function renderAll(){ renderStats(); renderPool(); renderPos(); renderTrades(); }
renderAll();
</script>
</body>
</html>
"""


if __name__ == "__main__":
    main()
