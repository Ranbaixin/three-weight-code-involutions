module

public import QuadAnchor
/-! Replay the exact four-point catalogue inside the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Anchor
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def at_1 : List (List ℕ) := []
theorem at_1_exact : anchorsAt 1 = at_1 := by decide +kernel
def at_2 : List (List ℕ) := []
theorem at_2_exact : anchorsAt 2 = at_2 := by decide +kernel
def at_3 : List (List ℕ) := [[0,3,5,6],[0,3,5,9],[0,3,6,17],[0,3,9,17],[0,3,12,15],[0,3,12,17],[0,3,15,48],[0,3,20,23],[0,3,21,22],[0,3,24,27],[0,3,26,37],[0,3,30,33]]
theorem at_3_exact : anchorsAt 3 = at_3 := by decide +kernel
def at_4 : List (List ℕ) := []
theorem at_4_exact : anchorsAt 4 = at_4 := by decide +kernel
def at_5 : List (List ℕ) := [[0,5,6,9],[0,5,9,18],[0,5,12,18]]
theorem at_5_exact : anchorsAt 5 = at_5 := by decide +kernel
def at_6 : List (List ℕ) := [[0,6,9,15],[0,6,9,17],[0,6,11,13],[0,6,12,17],[0,6,17,23],[0,6,18,20],[0,6,27,29],[0,6,27,33],[0,6,28,35],[0,6,30,33]]
theorem at_6_exact : anchorsAt 6 = at_6 := by decide +kernel
def at_7 : List (List ℕ) := [[0,7,11,12],[0,7,11,18],[0,7,14,18],[0,7,18,21],[0,7,26,33]]
theorem at_7_exact : anchorsAt 7 = at_7 := by decide +kernel
def at_8 : List (List ℕ) := []
theorem at_8_exact : anchorsAt 8 = at_8 := by decide +kernel

end ThreeWeight.Unrestricted.Joint.Anchor
