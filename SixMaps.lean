module
public import Match0
public import Match1
public import Match2
public import Match3
public import Match4
public import Match5
import Mathlib.Tactic.FinCases

/-! Finite certification of all six maps with the inverse orientation. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Eight

theorem all_identified (n : Template) : identified n := by
  rcases n with i|i
  · fin_cases i
    · exact identified0
    · exact identified1
    · exact identified2
  · fin_cases i
    · exact identified3
    · exact identified4
    · exact identified5

def FourCovered (g : V → ℤ) : Prop :=
  ∃ (i : Fin 8) (e : Unrestricted.Change) (a : V), topFour i ∧
    ∀ x, g (e (x+a)) = representative i x

theorem four_of_chart {g : V → ℤ} {n : Template}
    (L : Chart ≃ₗ[B] V) (a : V) (eq : ∀ z, g (L z+a)=entry n z) :
    FourCovered g :=
  from_chart (all_identified n) L a eq

theorem covered_of_four {g : V → ℤ} (h : FourCovered g) : Covered g := by
  obtain ⟨i,e,a,_,p⟩ := h
  exact ⟨i,e,a,p⟩

end ThreeWeight.Unrestricted.Four
