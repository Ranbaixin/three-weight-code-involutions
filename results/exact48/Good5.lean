module
public import CubicSigns
public import Count5

/-! A polynomial witness of degree at most three. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Twist Bias
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def terms5 : List Mon := [
  .unit,
  .triple 0 2 3,
  .triple 1 3 4,
  .triple 0 6 7,
  .triple 0 4 8,
  .triple 2 5 8]

theorem good5 : admissible (representative 5) := by
  apply good input5 total5 terms5
  decide +kernel

theorem score5 : score (representative 5)=323 :=
  (match_score input5).trans count5

end ThreeWeight.Unrestricted.Four
