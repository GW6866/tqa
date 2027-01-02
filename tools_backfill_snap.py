# -*- coding: utf-8 -*-
"""从 history/ 里的历史看板 HTML 回填 snap/ 极简快照（一次性工具）。
历史存档里嵌着当日完整的 var rawData = [...], 直接取出命中名单压成快照。
"""
import os, re, json
import main_turtle as T

HERE = os.path.dirname(os.path.abspath(__file__))
HIST = os.path.join(HERE, "history")
os.makedirs(T.SNAP_DIR, exist_ok=True)
dec = json.JSONDecoder()
done = 0
for fn in sorted(os.listdir(HIST)):
    m = re.match(r"^海龟看板_(\d{4}-\d{2}-\d{2})\.html$", fn)
    if not m:
        continue
    date = m.group(1)
    dst = os.path.join(T.SNAP_DIR, "turtle_%s.json" % date.replace("-", ""))
    if os.path.exists(dst):
        continue
    with open(os.path.join(HIST, fn), encoding="utf-8") as fh:
        h = fh.read()
    i = h.find("var rawData")
    if i < 0:
        print("skip(no rawData)", fn); continue
    j = h.find("[", i)
    try:
        arr, _ = dec.raw_decode(h[j:])
    except Exception as e:
        print("skip(json)", fn, e); continue
    rows = [T.snap_row_from_result(r, date) for r in arr]
    with open(dst, "w", encoding="utf-8") as fh:
        json.dump({"d": date, "f": T.SNAP_FIELDS, "rows": rows}, fh, ensure_ascii=False, separators=(",", ":"))
    done += 1
    print("%s  %d 只  %.0fKB" % (date, len(rows), os.path.getsize(dst) / 1024))
print("回填完成：%d 天" % done)
