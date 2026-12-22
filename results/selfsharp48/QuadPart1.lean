module

public import QuadAnchor
/-! Replay the exact four-point catalogue inside the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Anchor
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def at_9 : List (List ℕ) := [[0,9,10,18],[0,9,10,23],[0,9,12,17],[0,9,14,19],[0,9,15,18],[0,9,18,20],[0,9,18,27],[0,9,19,21],[0,9,22,31],[0,9,28,35],[0,9,29,34],[0,9,30,33]]
theorem at_9_exact : anchorsAt 9 = at_9 := by decide +kernel
def at_10 : List (List ℕ) := [[0,10,18,23],[0,10,23,29],[0,10,23,33],[0,10,29,33]]
theorem at_10_exact : anchorsAt 10 = at_10 := by decide +kernel
def at_11 : List (List ℕ) := [[0,11,12,22],[0,11,13,18],[0,11,19,24],[0,11,22,33],[0,11,23,28],[0,11,28,33]]
theorem at_11_exact : anchorsAt 11 = at_11 := by decide +kernel
def at_12 : List (List ℕ) := [[0,12,15,18],[0,12,17,18],[0,12,17,23],[0,12,18,27],[0,12,19,21],[0,12,19,26],[0,12,19,31],[0,12,19,35],[0,12,21,22],[0,12,22,26],[0,12,22,35],[0,12,23,27],[0,12,23,34],[0,12,23,39],[0,12,25,35],[0,12,25,38],[0,12,27,33],[0,12,29,34],[0,12,30,33]]
theorem at_12_exact : anchorsAt 12 = at_12 := by decide +kernel
def at_13 : List (List ℕ) := [[0,13,14,18],[0,13,18,21],[0,13,18,31],[0,13,23,26],[0,13,23,35],[0,13,26,33]]
theorem at_13_exact : anchorsAt 13 = at_13 := by decide +kernel
def at_14 : List (List ℕ) := [[0,14,19,24],[0,14,19,33],[0,14,22,24],[0,14,22,33],[0,14,23,25],[0,14,23,37],[0,14,25,33],[0,14,28,33]]
theorem at_14_exact : anchorsAt 14 = at_14 := by decide +kernel
def at_15 : List (List ℕ) := [[0,15,18,23],[0,15,18,24],[0,15,18,33],[0,15,23,24],[0,15,23,33],[0,15,24,33],[0,15,29,33],[0,15,48,63]]
theorem at_15_exact : anchorsAt 15 = at_15 := by decide +kernel
def at_16 : List (List ℕ) := []
theorem at_16_exact : anchorsAt 16 = at_16 := by decide +kernel

end ThreeWeight.Unrestricted.Joint.Anchor
