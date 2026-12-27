"""Check an output directory against the seven independent finite computations."""
import hashlib
from pathlib import Path
import re
import runpy
import sys

HERE = Path(__file__).resolve().parent
TABLES = ("all32", "short31", "layers32", "geometry32", "missed32", "rebuild32", "rank32")
RELATIONS = runpy.run_path(str(HERE / "verify_tables.py"))["verify"]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def verify(directory):
    names = {key + ".txt" for key in TABLES}
    check(directory.is_dir() and not directory.is_symlink(), "bad directory")
    check({p.name for p in directory.iterdir()} == names, "unexpected output set")
    sums = {}
    for line in (HERE / "OUTPUTS.sha256").read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ")
        check(re.fullmatch(r"[0-9a-f]{64}", digest) and name not in sums, "bad checksum")
        sums[name] = digest
    check(sums.keys() == names, "unexpected checksum set")
    for name in sorted(sums):
        table = directory / name
        check(table.is_file() and not table.is_symlink(), "not a regular table")
        check(hashlib.sha256(table.read_bytes()).hexdigest() == sums[name], name)
    RELATIONS(directory)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Give one output directory.")
    verify(Path(sys.argv[1]))
