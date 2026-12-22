module

public import QuadAnchor
/-! Replay the exact four-point catalogue inside the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Anchor
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def at_57 : List (List ℕ) := []
theorem at_57_exact : anchorsAt 57 = at_57 := by decide +kernel
def at_58 : List (List ℕ) := []
theorem at_58_exact : anchorsAt 58 = at_58 := by decide +kernel
def at_59 : List (List ℕ) := []
theorem at_59_exact : anchorsAt 59 = at_59 := by decide +kernel
def at_60 : List (List ℕ) := []
theorem at_60_exact : anchorsAt 60 = at_60 := by decide +kernel
def at_61 : List (List ℕ) := []
theorem at_61_exact : anchorsAt 61 = at_61 := by decide +kernel
def at_62 : List (List ℕ) := []
theorem at_62_exact : anchorsAt 62 = at_62 := by decide +kernel
def at_63 : List (List ℕ) := []
theorem at_63_exact : anchorsAt 63 = at_63 := by decide +kernel

end ThreeWeight.Unrestricted.Joint.Anchor
