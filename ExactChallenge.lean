module
public import ExactIndices

/- Standalone comparison only. The proof side cannot import this module. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Finset

def catalog : Finset (Fin 8) := {0,1,4,5}
def admissible (g : V → ℤ) : Prop :=
  IsSign g ∧ (∀ u, IsQuad (diff g u)) ∧ ∑ x, g x = -184
def represents (g : V → ℤ) (i : Fin 8) : Prop :=
  ∃ (e : Unrestricted.Change) (a : V), ∀ x, g (e (x+a))=representative i x
def FourCovered (g : V → ℤ) : Prop :=
  ∃ (i : Fin 8) (e : Unrestricted.Change) (a : V), topFour i ∧
    ∀ x, g (e (x+a)) = representative i x

theorem exact_classification :
    catalog.card=4 ∧
    (∀ i ∈ catalog, admissible (representative i)) ∧
    ∀ g : V → ℤ, admissible g → ∃! i, i ∈ catalog ∧ represents g i := by sorry

theorem coverage : Coverage := by sorry

theorem four_covered (g : V → ℤ) (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (sum : ∑ v, g v = -184) : FourCovered g := by sorry

theorem separated {i j : Fin 8} (hi : i ∈ catalog) (hj : j ∈ catalog)
    (eq : represents (representative i) j) : i=j := by sorry

end ThreeWeight.Unrestricted.Four
