module
public import Certificate

/- Comparison only. Neither this file nor its declarations can be imported
by the solution. In particular the main statement has no auxiliary premises. -/
@[expose] public section
namespace ThreeWeight

theorem maximum_arbitrary_columns :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ Module.finrank (ZMod 2) C = k} 8 :=
  by sorry

theorem arbitrary_dimension_bound (C : Code) (hw : AllowedWeights C) :
    Module.finrank (ZMod 2) C ≤ 8 := by sorry

theorem maximum_arbitrary_three :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 := by sorry

namespace Unrestricted
open Bias
open scoped Classical

theorem projective_eight :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 := by sorry

theorem no_finite_instance : ¬ FiniteInstance := by sorry

theorem Repeat.reduction (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hw : AllowedWeights C) : FiniteInstance := by sorry

def SpectrumCover : Prop := ∀ g, Spectrum g → Covered g

theorem spectrum_covered : SpectrumCover := by sorry

theorem no_columns : NoColumns := by sorry

theorem model_excluded : ¬∃ A : Generator, Lift model A := by sorry

theorem rank_two_exists (g : V → ℤ) (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (total : ∑ x, g x = -184) :
    ∃ u : V, u ≠ 0 ∧ ac g u = 256 ∧ Fintype.card (rad (diff g u)) = 128 := by sorry

def RankTwoCoverage : Prop :=
  ∀ (g : V → ℤ), IsSign g → (∀ u, IsQuad (diff g u)) → ∑ x, g x = -184 →
    ∀ u : V, u ≠ 0 → ac g u = 256 → Fintype.card (rad (diff g u)) = 128 → Covered g

theorem coverage_of_rank_two (h : RankTwoCoverage) : Coverage := by sorry

theorem Flats.aperiodic {g : V → ℤ} (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (total : ∑ x, g x = -184) (u : V) (ne : u ≠ 0) :
    ¬∀ x, g (x+u) = g x := by sorry

end Unrestricted
end ThreeWeight
