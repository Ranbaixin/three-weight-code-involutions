"""Exercise rejection of altered data and mismatched source versions offline."""

import argparse
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory


def load(name):
    return run_path(str(Path(__file__).resolve().with_name(name + ".py")))


def reject(reason, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        if reason in str(exc):
            print(f"rejected {reason}")
            return
        raise
    raise ValueError(f"accepted {reason}")


def main(root):
    check = load("verify")
    files = check["snapshot"](root)
    sub = check["PROJECT"]
    source = root / sub

    # Exercise the numerical tests below the whole-snapshot guard.
    graph = load("graph")
    rows = graph["verify"](graph["generate"]()[0])
    data = graph["read_sources"](source)
    graph["compare_segments"](data, rows)
    key = "Peer32MetricBlock0"
    data[key] = data[key].replace(str(rows[0].word), str(rows[0].word ^ 1), 1)
    reject("packed witness 0", graph["compare_segments"], data, rows)

    rebuild = load("rebuild")
    inputs = rebuild["read_sources"](source)
    cases, _ = rebuild["compute"](inputs)
    rebuild["self_test"](inputs, cases)

    samples = load("samples")
    raw = {k: files[f"{sub}/{k}.lean"] for k in samples["SOURCES"]}
    result = samples["verify"](raw)
    name = "Hyper32Sample5"
    observed = raw[name].decode()
    case = result["cases"][name]
    reject("Sample5: answer", samples["compare_case"], name,
           observed.replace("transversals edge = 272", "transversals edge = 160"), case)
    changed = {**case, "mask": list(reversed(case["mask"]))}
    reject("Sample5.mask", samples["compare_case"], name, observed, changed)

    # A change outside the compared numbers must also invalidate the run.
    with TemporaryDirectory() as tmp:
        test = Path(tmp).resolve()
        for path, data in files.items():
            p = test / path
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
        check["snapshot"](test)
        reject("output already exists", check["run"], test, test)
        reject("outside both", check["run"], test, test / "new")
        p = test / sub / "Peer32MetricH.lean"
        original = p.read_bytes()
        p.write_bytes(original.replace(b"frobenius ^ i.val", b"frobenius ^ 0", 1))
        reject("input digest mismatch", check["snapshot"], test)
        p.write_bytes(original)
        p.with_name("Extra.lean").write_bytes(b"")
        reject("exactly 417", check["snapshot"], test)
        p.unlink()
        reject("input digest mismatch", check["snapshot"], test)
    print("All controls passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    main(parser.parse_args().checkout.resolve(strict=True))
