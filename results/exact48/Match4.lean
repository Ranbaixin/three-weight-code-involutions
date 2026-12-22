module
public import ChartMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Explicit map 4. All binary inputs checked by reduction in the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Eight
set_option maxRecDepth 32768
set_option maxHeartbeats 6500000

def map4 (z : Chart) : V := ![z.2.1 + z.2.2.1, z.1.1.2.2, z.1.2.1, z.1.1.1 + z.1.1.2.1, z.1.1.2.1, z.1.2.2.2, z.2.2.2, z.2.1, z.1.2.1 + z.1.2.2.1]

theorem identified4 : identified (.inr 1) := by
  refine identify _ 5 ![1,1,1,1,1,1,0,1,1] (by unfold topFour; decide) map4 ?_ ?_ ?_
  · intro x y
    funext t
    fin_cases t <;> simp [map4]
    all_goals ring
  · decide +kernel
  · simp only [entry,middle,lastSlice,diag,ref,← punct_eq]
    decide +kernel

end ThreeWeight.Unrestricted.Four
