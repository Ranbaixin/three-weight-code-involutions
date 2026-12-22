module
public import CubicSigns
public import Count0

/-! A polynomial witness of degree at most three. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Twist Bias
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def terms0 : List Mon := [
  .pair 0 1,
  .pair 0 2,
  .pair 1 3,
  .pair 2 3,
  .pair 0 4,
  .pair 2 4,
  .triple 0 2 4,
  .pair 1 5,
  .pair 3 5,
  .triple 1 3 5,
  .pair 4 5,
  .lin 6,
  .pair 0 6,
  .pair 1 6,
  .triple 0 1 6,
  .lin 7,
  .pair 2 7,
  .pair 3 7,
  .triple 2 3 7,
  .lin 8,
  .pair 4 8,
  .pair 5 8,
  .triple 4 5 8]

theorem good0 : admissible (representative 0) := by
  apply good input0 total0 terms0
  decide +kernel

theorem score0 : score (representative 0)=303 :=
  (match_score input0).trans count0

end ThreeWeight.Unrestricted.Four
