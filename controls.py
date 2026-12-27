"""Reject specific damage. Run from the same clean directory as verify.py."""

import runpy
from copy import deepcopy
from pathlib import Path


lib = runpy.run_path(str(Path(__file__).resolve().with_name("verify.py")))
masks, data = lib["inputs"]()
signs = lib["sign_tests"]
extension = lib["extension"]
columns = lib["columns"]
replace = lib["replace"]
accepted = []


def reject(why, test, *args):
    try:
        test(*args)
    except ValueError as exc:
        if str(exc) == why:
            accepted.append(why)
            return
        raise
    raise RuntimeError("test unexpectedly passed: " + why)


bad = deepcopy(masks)
bad[0].append(bad[0][0])
reject("monomials", signs, bad, data["maps"])
bad = deepcopy(masks)
bad[0].remove(0)
reject("positive count", signs, bad, data["maps"])
bad = deepcopy(data["maps"])
reject("table length", signs, masks, bad[1:])
bad[0][0] = 1
reject("map indices", signs, masks, bad)
bad = deepcopy(data["maps"])
bad[0][2][2] = 0
reject("singular", signs, masks, bad)
bad = deepcopy(data["maps"])
bad[0][3] ^= 1
reject("Walsh identity", signs, masks, bad)
bad = deepcopy(data["maps"])
bad[0][3] ^= 33
reject("affine identity", signs, masks, bad)
first = data["columns"]["I"]
reject("columns", columns, first[:-1], 4)
reject("profile", columns, first, 3)
reject("all word weights", columns, first[:-1] + [254], 4)
freq = lib["labels"](first)
reject("plane", extension, freq, [1, 3, 5, 6], 2)
reject("plane mass", extension, freq, [12, 13, 14, 15], 2)
reject("extensions", extension, freq, [1, 3, 5, 7], 1)
reject("move source", replace, first, [0, 1, 2, 3], 4)
reject("move direction", replace, first, [1, 94, 177, 238], 1 ^ 94)
print(len(accepted), "damaged inputs rejected for their expected reasons.")
