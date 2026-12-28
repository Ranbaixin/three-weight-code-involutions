"""Regenerate the ShortBinaryCodes certificate data in a new directory (offline)."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
PROJECT = "LeanPool/ShortBinaryCodes"
INPUTS = "7d1e192ccc38466a53ee24dc2ce670ce50384338c282830cac9020477b907664"
OUTPUTS = "f6ce6417b58dbe745a490b8ead5871d7a0cbd3e9e8d03cf716907241f090df5f"
SCRIPTS = {
    "graph": "bf3a77d548924c7f8e60537712615d4a4d4816a429d6fff1e06079ca7d82f564",
    "rebuild": "7bae3bfb6cecd9f987dd17ba3cbc4ebf477076249b6c1322ef548743683b6ad5",
    "samples": "08694e329f8a3fd9866439111c4864d70bbd65d650e039a8670a2469ec0970bf",
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return sha256(data).hexdigest()


def read(base, path):
    require(path.resolve() == base / path.relative_to(base) and not path.is_symlink(),
            f"unexpected link at {path.name}")
    require(path.is_file() and path.stat().st_size <= 2**20, f"missing or invalid {path.name}")
    return path.read_bytes()


def snapshot(root):
    """Freeze one project. Other Lean Pool projects are out of scope."""
    part = root / PROJECT
    require(part.resolve() == part and part.is_dir(), "expected LeanPool/ShortBinaryCodes")
    paths = [part.with_suffix(".lean"), root / "LeanPool/projects/short-binary.yaml"]
    paths.extend(part.iterdir())
    require(len(paths) == 417, "expected exactly 417 project files")
    sources = {}
    for path in sorted(paths, key=lambda p: p.as_posix()):
        name = path.relative_to(root).as_posix()
        sources[name] = read(root, path)
    manifest = "".join(f"{sha(data)}  {name}\n" for name, data in sources.items())
    require(sha(manifest.encode()) == INPUTS, "input digest mismatch")
    return sources


def inventory(output):
    paths = list(output.rglob("*"))
    require(not any(p.is_symlink() for p in paths), "output link")
    require({p.name for p in paths if p.is_dir()} == set(SCRIPTS)
            and len(paths) == 10, "unexpected output layout")
    rows = [f"{sha(read(output, p))}  {p.relative_to(output).as_posix()}\n"
            for p in sorted(paths, key=lambda p: p.as_posix()) if not p.is_dir()]
    manifest = read(HERE, HERE / "OUTPUTS.sha256")
    require(len(rows) == 7 and sha(manifest) == OUTPUTS
            and "".join(rows).encode() == manifest, "output digest mismatch")


def run(checkout, dest):
    require(not checkout.is_symlink(), "expected a directory, not a link")
    root = checkout.resolve(strict=True)
    require(not dest.is_symlink() and not dest.exists(), "output already exists")
    require(dest.parent.is_dir(), "missing output parent")
    out = dest.resolve()
    require(not out.is_relative_to(root) and not out.is_relative_to(HERE),
            "output must be outside both checkouts")
    sources = snapshot(root)
    scripts = {key: read(HERE, HERE / (key + ".py")) for key in SCRIPTS}
    require(all(sha(v) == SCRIPTS[k] for k, v in scripts.items()), "tool digest mismatch")
    # Run only the pinned local tools. The supplied Lean files are inert data.
    with TemporaryDirectory(dir=out.parent) as tmp:
        work = Path(tmp).resolve()
        for name, data in sources.items():
            path = work / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        stage = work / "reports"
        stage.mkdir()
        for key, data in scripts.items():
            script = work / (key + ".py")
            script.write_bytes(data)
            subprocess.run([sys.executable, "-IB", script, work / PROJECT,
                            "--out", stage / key], check=True, stdout=subprocess.DEVNULL)
            print(f"{key} passed")
        inventory(stage)
        out.mkdir(mode=0o700)
        for directory in sorted(stage.iterdir()):
            target = out / directory.name
            target.mkdir()
            for file in sorted(directory.iterdir()):
                with (target / file.name).open("xb") as stream:
                    stream.write(file.read_bytes())
        inventory(out)
    print("Verified 417 inputs and 7 outputs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("checkout", type=Path, help="root of the pinned Lean Pool checkout")
    parser.add_argument("--out", type=Path, required=True, help="new directory outside both trees")
    opts = parser.parse_args()
    try:
        run(opts.checkout, opts.out)
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"verify: {exc}\n")
