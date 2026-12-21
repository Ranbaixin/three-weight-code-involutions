module

public import QuadAnchor
/-! Replay the exact four-point catalogue inside the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Anchor
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def at_25 : List (List ℕ) := []
theorem at_25_exact : anchorsAt 25 = at_25 := by decide +kernel
def at_26 : List (List ℕ) := [[0,26,37,63],[0,26,47,53]]
theorem at_26_exact : anchorsAt 26 = at_26 := by decide +kernel
def at_27 : List (List ℕ) := []
theorem at_27_exact : anchorsAt 27 = at_27 := by decide +kernel
def at_28 : List (List ℕ) := [[0,28,31,33],[0,28,31,43],[0,28,35,48],[0,28,35,63]]
theorem at_28_exact : anchorsAt 28 = at_28 := by decide +kernel
def at_29 : List (List ℕ) := [[0,29,30,33],[0,29,30,43],[0,29,34,63],[0,29,38,42],[0,29,46,51]]
theorem at_29_exact : anchorsAt 29 = at_29 := by decide +kernel
def at_30 : List (List ℕ) := [[0,30,33,63],[0,30,43,53]]
theorem at_30_exact : anchorsAt 30 = at_30 := by decide +kernel
def at_31 : List (List ℕ) := [[0,31,33,42],[0,31,42,53],[0,31,46,49],[0,31,47,48]]
theorem at_31_exact : anchorsAt 31 = at_31 := by decide +kernel
def at_32 : List (List ℕ) := []
theorem at_32_exact : anchorsAt 32 = at_32 := by decide +kernel

end ThreeWeight.Unrestricted.Joint.Anchor
