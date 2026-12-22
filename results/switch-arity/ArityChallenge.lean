module
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.FieldTheory.Finiteness

@[expose] public section
namespace DiscreteTheory.Motion
open scoped Classical
noncomputable section
variable {G C : Type*} [AddCommGroup G]

def Preserves (A : G → C) (π : G → G) : Prop :=
  Function.Bijective π ∧ ∀ x y, A (π x + π y) = A (x + y)
def flip (u : G) (f : G → Bool) (x : G) := if f x then x+u else x
def spanAt (A : G → C) (u : G) :=
  AddSubgroup.closure {d | d = u ∨ A (d+u) ≠ A d}
def outside (H : AddSubgroup G) (x : G) : Bool := decide (x ∉ H)
def fits (A : G → C) (π : G → G) (x y z : G) :=
  ∃ L : G → G, Preserves A L ∧ (∀ p q, L (p+q) = L p + L q) ∧
    L x = π x ∧ L y = π y ∧ L z = π z
def free3 (x y z : G) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x+y ≠ 0 ∧ x+z ≠ 0 ∧ y+z ≠ 0 ∧ x+y+z ≠ 0
def obstruction (A : G → C) (π : G → G) :=
  ∃ x y z, free3 x y z ∧ free3 (π x) (π y) (π z) ∧ ¬fits A π x y z

theorem linear_on_pairs [Fintype G] (binary : ∀ x : G, x+x=0) (A : G → C)
    {u : G} (nonzero : u ≠ 0) (f : G → Bool)
    (good : Preserves A (flip u f)) (pointed : flip u f 0 = 0) (x y : G) :
    ∃ L : G → G, Preserves A L ∧ (∀ v w, L (v+w) = L v + L w) ∧
      L x = flip u f x ∧ L y = flip u f y := by sorry

theorem independent_test (binary : ∀ x : G, x+x=0) [Fintype G] (A : G → C)
    {u : G} (nonzero : u ≠ 0) (f : G → Bool)
    (good : Preserves A (flip u f)) (pointed : flip u f 0 = 0) :
    obstruction A (flip u f) ↔ 2 < Fintype.card (spanAt A u) ∧
      ¬ (∀ x y, flip u f (x+y) = flip u f x + flip u f y) := by sorry

theorem cutoff [Fintype G] (binary : ∀ x : G, x+x=0) (A : G → C) {u : G} (nonzero : u ≠ 0) :
    let π := flip u (outside (spanAt A u))
    Preserves A π ∧ π 0 = 0 ∧
      (obstruction A π ↔ 2 < Fintype.card (spanAt A u) ∧
        2 * Fintype.card (spanAt A u) < Fintype.card G) := by sorry

end
end DiscreteTheory.Motion
