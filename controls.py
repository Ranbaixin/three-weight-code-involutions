"""Run the verifier from its own directory against genuine and altered inputs."""

import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile


here = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("v3", here / "verify.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)


def reject(reason, fn, *args):
    try:
        fn(*args)
    except ValueError as problem:
        if str(problem) == reason:
            print("rejected:", reason)
            return
        raise
    raise RuntimeError("unexpected acceptance: " + reason)


def main(path):
    # Check the entire result, then distinguish a file pin failure from
    # internal mathematical failures on copies of the parsed public data.
    summary = (here / "report.json").read_bytes()
    v3.require(hashlib.sha256(summary).hexdigest() ==
               "60d451ada5500667c054ae87431cb85e5f97f551fd557c01a91ffcbabf0d7016",
               "report fingerprint")
    observed = json.dumps(v3.verify(path), indent=2) + "\n"
    v3.require(observed.encode() == summary, "result mismatch")
    print("verified: public source and all report fields")
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "modified.tex"
        f.write_bytes(path.read_bytes() + b"\n")
        reject("expected the unmodified v3 TeX source", v3.article, f)
    lines = v3.article(path)
    projected, _ = v3.lift_table(lines)

    def edit(i, old, new):
        lines2 = lines.copy()
        v3.require(old in lines[i], "control no longer matches")
        lines2[i] = lines[i].replace(old, new, 1)
        return lines2

    reject("heavy weight", v3.heavy_rows, edit(295, "32&", "33&"))
    reject("independence", v3.heavy_rows, edit(295, "027aaca35d4", "17f66d9f3b3"))
    reject("lift row", v3.lift_table, edit(578, "0908", "0008"))
    reject("projection statistics", v3.lift_table, edit(638, "324", "323"))
    reject("rank-five support", v3.rank_five, edit(851, " & 12 ", " & 13 "))
    reject("rank-five extension", v3.mass, edit(851, "2880", "2848"), projected)
    reject("rank-six stabilizer", v3.mass, edit(830, "1&16&8", "1&16&9"), projected)
    reject("printed mass totals", v3.mass, edit(802, "517769", "517768"), projected)
    reject("mass balance", v3.mass, lines, projected[:-1])
    print("all ten controls rejected")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -IB controls.py 2612.10246v3.tex")
    main(Path(sys.argv[1]))
