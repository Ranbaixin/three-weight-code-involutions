module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
@[expose] public section
namespace ThreeWeight.General
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
abbrev Space (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)
def wt (x : Fin n → ZMod 2) : ℕ := (univ.filter fun i => x i ≠ 0).card
namespace Pairs

def profile (t n : ℕ) (C : Space n) : Prop :=
  ∀ x : C, x ≠ 0 →
    wt x.val = (n-t)/2 ∨ wt x.val = n/2 ∨ wt x.val = (n+t)/2

def distinct {n : ℕ} (C : Space n) : Prop :=
  (∀ i : Fin n, ∃ x : C, x.val i ≠ 0) ∧
  ∀ i j : Fin n, (∀ x : C, x.val i = x.val j) → i = j

def allThree (t n : ℕ) (C : Space n) : Prop :=
  (∃ x : C, wt x.val = (n-t)/2) ∧ (∃ x : C, wt x.val = n/2) ∧
    (∃ x : C, wt x.val = (n+t)/2)

theorem maximum (u t n : ℕ) (hu : 3 ≤ u) (ht : t = 2^u) (hn : n = t*(t-1)) :
    IsGreatest {k | ∃ C : Space n, Module.finrank (ZMod 2) C = k ∧ profile t n C} (3*u) := by sorry

theorem spectrum (u t n : ℕ) (hu : 3 ≤ u) (ht : t = 2^u) (hn : n = t*(t-1))
    (k : ℕ) :
    (∃ C : Space n, Module.finrank (ZMod 2) C = k ∧ profile t n C ∧
      distinct C ∧ allThree t n C) ↔ 2*u < k ∧ k ≤ 3*u := by sorry

end Pairs
end
end ThreeWeight.General
