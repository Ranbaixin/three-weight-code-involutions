"""Exercise the two different failure modes on throwaway copies of the tables."""
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
checks = runpy.run_path(str(HERE / "verify.py"))
verify = checks["verify"]
relations = checks["RELATIONS"]
edits = {
    "all32": ("orbit=32 stabilizer=155", "orbit=32 stabilizer=156"),
    "short31": ("10912, 31, 1)", "10913, 31, 1)"),
    "layers32": ("t=272 levels 10,11,12 = 856", "t=272 levels 10,11,12 = 857"),
    "geometry32": ("19998720", "19998721"),
    "missed32": ("3 0 0 0 310", "3 0 0 0 309"),
    "rebuild32": ("cross-isomorphisms 5", "cross-isomorphisms 4"),
    "rank32": ("e=3 c=0 k=5 r=2 A12=3", "e=3 c=0 k=5 r=2 A12=4"),
}


def reject(check, d, message):
    try:
        check(d)
    except ValueError as exc:
        if str(exc) != message:
            raise
        return
    raise RuntimeError("accepted altered output")


def main():
    if edits.keys() != set(checks["TABLES"]):
        raise RuntimeError("control coverage")
    messages = dict(all32="orbit size", short31="length-31 quotient layers",
                    layers32="extension control", geometry32="graph count",
                    missed32="puncturing spectrum", rebuild32="incidence summary",
                    rank32="mask range")
    verify(HERE / "expected")
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        for key in edits:
            f = key + ".txt"
            (d / f).write_bytes((HERE / "expected" / f).read_bytes())
        for key, (old, new) in edits.items():
            p = d / (key + ".txt")
            b = p.read_bytes()
            if old.encode() not in b:
                raise RuntimeError("stale control")
            p.write_bytes(b.replace(old.encode(), new.encode(), 1))
            reject(verify, d, p.name)
            reject(relations, d, messages[key])
            p.write_bytes(b)
        extra = d / "other.txt"
        extra.touch()
        reject(verify, d, "unexpected output set")
        extra.unlink()
        (d / "rank32.txt").unlink()
        reject(verify, d, "unexpected output set")
    print("Rejected seven mutations twice each, an extra table and a missing table.")


if __name__ == "__main__":
    main()
