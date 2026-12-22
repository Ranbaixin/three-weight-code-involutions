module

public import QuadAnchor
/-! Replay the exact four-point catalogue inside the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Anchor
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def at_17 : List (List ℕ) := []
theorem at_17_exact : anchorsAt 17 = at_17 := by decide +kernel
def at_18 : List (List ℕ) := [[0,18,28,35],[0,18,29,34],[0,18,29,39],[0,18,30,33],[0,18,31,37]]
theorem at_18_exact : anchorsAt 18 = at_18 := by decide +kernel
def at_19 : List (List ℕ) := [[0,19,29,35],[0,19,29,38],[0,19,31,33]]
theorem at_19_exact : anchorsAt 19 = at_19 := by decide +kernel
def at_20 : List (List ℕ) := [[0,20,23,43]]
theorem at_20_exact : anchorsAt 20 = at_20 := by decide +kernel
def at_21 : List (List ℕ) := [[0,21,42,63]]
theorem at_21_exact : anchorsAt 21 = at_21 := by decide +kernel
def at_22 : List (List ℕ) := [[0,22,26,33],[0,22,29,35],[0,22,31,33]]
theorem at_22_exact : anchorsAt 22 = at_22 := by decide +kernel
def at_23 : List (List ℕ) := [[0,23,26,37],[0,23,27,33],[0,23,27,43],[0,23,28,35],[0,23,29,34],[0,23,30,33]]
theorem at_23_exact : anchorsAt 23 = at_23 := by decide +kernel
def at_24 : List (List ℕ) := [[0,24,29,39],[0,24,47,55]]
theorem at_24_exact : anchorsAt 24 = at_24 := by decide +kernel

end ThreeWeight.Unrestricted.Joint.Anchor
