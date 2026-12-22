module

public import QuadAnchor
/-! Replay the exact four-point catalogue inside the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Anchor
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def at_33 : List (List ℕ) := []
theorem at_33_exact : anchorsAt 33 = at_33 := by decide +kernel
def at_34 : List (List ℕ) := []
theorem at_34_exact : anchorsAt 34 = at_34 := by decide +kernel
def at_35 : List (List ℕ) := []
theorem at_35_exact : anchorsAt 35 = at_35 := by decide +kernel
def at_36 : List (List ℕ) := []
theorem at_36_exact : anchorsAt 36 = at_36 := by decide +kernel
def at_37 : List (List ℕ) := []
theorem at_37_exact : anchorsAt 37 = at_37 := by decide +kernel
def at_38 : List (List ℕ) := []
theorem at_38_exact : anchorsAt 38 = at_38 := by decide +kernel
def at_39 : List (List ℕ) := []
theorem at_39_exact : anchorsAt 39 = at_39 := by decide +kernel
def at_40 : List (List ℕ) := []
theorem at_40_exact : anchorsAt 40 = at_40 := by decide +kernel

end ThreeWeight.Unrestricted.Joint.Anchor
