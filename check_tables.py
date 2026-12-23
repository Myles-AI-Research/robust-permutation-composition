"""Recalculate all three LaTeX tables from the archived observations."""
import json
import re
from decimal import Decimal as D, ROUND_HALF_UP
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parent

def load(name):
    return [json.loads(line, parse_float=D)
            for line in (ROOT / name).read_text(encoding="utf8").splitlines()]

def require(ok, message):
    if not ok:
        raise ValueError(message)

def percent(hits):
    return D(sum(hits)) * 100 / (1280 * len(hits))

def check_row(row, computed, time_index=None):
    label, *cells = row
    require(len(cells) == len(computed), f"Column count for {label}")
    for index, (value, printed) in enumerate(zip(computed, cells)):
        unit = D("1") if time_index == index else D("0.01")
        expected = value.quantize(unit, rounding=ROUND_HALF_UP)
        require(D(printed) == expected, f"{label}, column {index+2}: {printed} vs {expected}")

def main():
    paper = (ROOT / "paper.tex").read_text(encoding="utf8")
    tables = re.findall(r"\\midrule(.*?)\\bottomrule", paper, re.S)
    rows = [[line.strip().removesuffix(r"\\").strip().split(" & ")
             for line in block.strip().splitlines()] for block in tables]
    require(list(map(len, rows)) == [10, 6, 3], "Unexpected table structure")
    data = load("results.jsonl")
    follow = load("follow.jsonl")
    methods = ["fold", "consensus", "spectral", "sdp", "compiled", "plain",
               "local", "closed", "recovered", "relabel"]
    for tab, names in [(0, methods), (2, ["chars", "chars-relabel", "chars-augment"])]:
        for row, method in zip(rows[tab], names, strict=True):
            group = [x for x in data if (x["case"], x["design"], x["name"])
                     == ("swap5", "paired", method)]
            require(sorted(x["seed"] for x in group) == list(range(18091, 18097)), method)
            scores = [percent([x[key] for x in group]) for key in ("a3", "a6", "a12")]
            scores.insert(2, percent([min(x["a6"] for x in group)]))
            if tab == 0:
                scores.append(median(x["sec"] for x in group) * 1000)
            check_row(row, scores, 4)
    names = ["plain", "local", "recovered", "select", "local", "closed"]
    for j, (row, method) in enumerate(zip(rows[1], names, strict=True)):
        design = "thin" if j < 4 else "random"
        group = [x for x in follow if (x["N"], x["design"], x["case"], x["name"])
                 == (960, design, "swap5", method)]
        require(sorted(x["seed"] for x in group) == list(range(19201, 19209)), method)
        hits = [x["hits"] for x in group]
        if j == 0:
            require(sum(hits) == 3649, "Paired plain numerator in Table 2")
        timed = [x["timed"] if x["timed"] is not None else x["hits"]
                 for x in group if x["timed"] is not None or x["sec"] <= D("0.20")]
        require(len(timed) == len(group), f"Missing 0.20 s score for {method}")
        check_row(row, [percent(hits), percent([min(hits)]),
                        median(x["sec"] for x in group) * 1000, percent(timed)], 2)
    print("All 86 numerical entries in the three tables match the archived records.")

if __name__ == "__main__":
    main()
