module
public import OriginTwo
public import OriginFour
public import RankRoute

/-! Original length, dimension, weight set and projectivity.
Only the normal-form classification is left in the three corollaries. -/
@[expose] public section
namespace ThreeWeight.Unrestricted
open Joint.Check

theorem no_columns : NoColumns := from_branches two_impossible four_impossible

theorem model_excluded : ¬∃ A : Generator, Lift model A := no_columns

theorem nine_of_spectrum (cov : SpectrumCover) :
    ¬∃ C : Code, Module.finrank (ZMod 2) C = 9 ∧ Projective C ∧ AllowedWeights C :=
  exclude_nine cov no_columns

theorem maximum_of_spectrum (cov : SpectrumCover) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  sharp cov no_columns

theorem three_of_spectrum (cov : SpectrumCover) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  sharp_three cov no_columns

end ThreeWeight.Unrestricted
