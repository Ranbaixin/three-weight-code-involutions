module
public import CubicSigns
public import Count4

/-! A polynomial witness of degree at most three. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Twist Bias
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def terms4 : List Mon := [
  .unit,
  .triple 0 1 2,
  .lin 5,
  .pair 0 5,
  .pair 1 5,
  .triple 0 4 6,
  .triple 0 3 7,
  .pair 5 7,
  .triple 1 5 7,
  .lin 8,
  .pair 0 8,
  .pair 2 8,
  .pair 3 8,
  .triple 2 3 8,
  .triple 0 5 8]

theorem good4 : admissible (representative 4) := by
  apply good input4 total4 terms4
  decide +kernel

theorem score4 : score (representative 4)=301 :=
  (match_score input4).trans count4

end ThreeWeight.Unrestricted.Four
