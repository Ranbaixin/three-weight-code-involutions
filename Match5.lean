module
public import ChartMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Explicit map 5. All binary inputs checked by reduction in the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Eight
set_option maxRecDepth 32768
set_option maxHeartbeats 6500000

def map5 (z : Chart) : V := ![z.2.1 + z.2.2.1, z.1.1.1, z.1.2.1, z.1.2.2.2, z.2.2.2, z.1.1.2.1, z.2.1, z.1.1.2.2, z.1.2.2.1]

theorem identified5 : identified (.inr 2) := by
  refine identify _ 4 ![1,0,0,0,0,1,1,0,1] (by unfold topFour; decide) map5 ?_ ?_ ?_
  · intro x y
    funext t
    fin_cases t <;> simp [map5]
    all_goals ring
  · decide +kernel
  · simp only [entry,middle,lastSlice,diag,ref,← punct_eq]
    decide +kernel

end ThreeWeight.Unrestricted.Four
