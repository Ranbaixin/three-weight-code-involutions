module
public import CubicSigns
public import Count1

/-! A polynomial witness of degree at most three. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Twist Bias
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def terms1 : List Mon := [
  .unit,
  .pair 0 5,
  .triple 0 2 5,
  .triple 1 3 6,
  .pair 5 8,
  .triple 1 5 8,
  .triple 4 7 8]

theorem good1 : admissible (representative 1) := by
  apply good input1 total1 terms1
  decide +kernel

theorem score1 : score (representative 1)=343 :=
  (match_score input1).trans count1

end ThreeWeight.Unrestricted.Four
