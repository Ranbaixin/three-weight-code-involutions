module
public import ChartMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Explicit map 1. All binary inputs checked by reduction in the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Eight
set_option maxRecDepth 32768
set_option maxHeartbeats 6500000

def map1 (z : Chart) : V := ![z.1.1.1, z.2.2.2, z.1.2.1, z.2.1, z.2.1 + z.2.2.1, z.1.2.2.2, z.1.1.2.1, z.1.1.2.2, z.1.2.2.1]

theorem identified1 : identified (.inl 1) := by
  refine identify _ 5 ![1,0,1,1,1,1,1,1,1] (by unfold topFour; decide) map1 ?_ ?_ ?_
  · intro x y
    funext t
    fin_cases t <;> simp [map1]
    all_goals ring
  · decide +kernel
  · simp only [entry,middle,lastSlice,next28,first28,both,ref,← punct_eq]
    decide +kernel

end ThreeWeight.Unrestricted.Four
