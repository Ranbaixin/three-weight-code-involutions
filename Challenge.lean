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
def pairs (C : Space n) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ (∀ x : C, x.val i = x.val j) then (1:ℤ) else 0
theorem moments (C : Space n) (k : ℕ) (t h M : ℤ) (dim : Module.finrank (ZMod 2) C = k)
    (mass : 2*M = (n:ℤ)^2-n)
    (s : ∀ x : C, x ≠ 0 → (n:ℤ)-2*(wt x.val : ℤ) = 0 ∨ ((n:ℤ)-2*(wt x.val : ℤ))^2 = t^2) :
    ∃ q : ℤ, 4*(2:ℤ)^k*q = (n:ℤ)^4 + t^2*(2^k*(n+2*pairs C)-(n:ℤ)^2)
        - 2^k*(n+2*pairs C)^2 ∧
      0 ≤ q - (2*h+1)*(M-pairs C) + h*(h+1)*((2:ℤ)^k-1) := by sorry

end Pairs
end
end ThreeWeight.General
