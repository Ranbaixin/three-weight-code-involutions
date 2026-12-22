module

public import QuadAnchor
/-! Replay the exact four-point catalogue inside the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Anchor
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def at_41 : List (List ℕ) := []
theorem at_41_exact : anchorsAt 41 = at_41 := by decide +kernel
def at_42 : List (List ℕ) := []
theorem at_42_exact : anchorsAt 42 = at_42 := by decide +kernel
def at_43 : List (List ℕ) := []
theorem at_43_exact : anchorsAt 43 = at_43 := by decide +kernel
def at_44 : List (List ℕ) := []
theorem at_44_exact : anchorsAt 44 = at_44 := by decide +kernel
def at_45 : List (List ℕ) := []
theorem at_45_exact : anchorsAt 45 = at_45 := by decide +kernel
def at_46 : List (List ℕ) := []
theorem at_46_exact : anchorsAt 46 = at_46 := by decide +kernel
def at_47 : List (List ℕ) := []
theorem at_47_exact : anchorsAt 47 = at_47 := by decide +kernel
def at_48 : List (List ℕ) := []
theorem at_48_exact : anchorsAt 48 = at_48 := by decide +kernel

end ThreeWeight.Unrestricted.Joint.Anchor
