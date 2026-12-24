module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace ThreeWeight.General
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
abbrev Space (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)
def wt (w : Fin n → ZMod 2) : ℕ := (univ.filter fun i => w i ≠ 0).card
variable (C : Space n)

theorem dimension_obstruction (b : ℤ)
    (hw : ∀ x : C, x ≠ 0 → (n:ℤ)-2*(wt x.val : ℤ) = 0 ∨ ((n:ℤ)-2*(wt x.val : ℤ))^2 = 2*b) :
    (2:ℤ) ^ Module.finrank (ZMod 2) C * (2*(n:ℤ)^2-(b+1)^2) ≤
      (n:ℤ)^4 - 2*b*(n:ℤ)^2 := by sorry

theorem cubic_divisibility (b : ℤ) (even : Even (n:ℤ))
    (hw : ∀ x : C, x ≠ 0 → (n:ℤ)-2*(wt x.val : ℤ) = 0 ∨ ((n:ℤ)-2*(wt x.val : ℤ))^2 = 2*b) :
    (2:ℤ) * 2^Module.finrank (ZMod 2) C ∣ (n:ℤ)^3 - 2*b*n := by sorry

theorem length32 (C : Space 32)
    (hw : ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20) :
    Module.finrank (ZMod 2) C ≤ 10 := by sorry

theorem length40 (C : Space 40)
    (hw : ∀ x : C, x ≠ 0 → wt x.val = 16 ∨ wt x.val = 20 ∨ wt x.val = 24) :
    Module.finrank (ZMod 2) C ≤ 10 := by sorry

theorem length96 (C : Space 96)
    (hw : ∀ x : C, x ≠ 0 → wt x.val = 40 ∨ wt x.val = 48 ∨ wt x.val = 56) :
    Module.finrank (ZMod 2) C ≤ 12 := by sorry

theorem ruledOut (n k t : ℕ)
    (par : (n,k,t) ∈ ([(120, 12, 24), (160, 13, 16), (168, 13, 24), (192, 12, 24), (192, 14, 16), (216, 13, 24), (24, 12, 8), (32, 11, 8), (64, 14, 16), (72, 12, 24), (96, 13, 16)] : List (ℕ × ℕ × ℕ)))
    (C : Space n) (dim : k ≤ Module.finrank (ZMod 2) C)
    (hw : ∀ x : C, x ≠ 0 → wt x.val = (n-t)/2 ∨ wt x.val = n/2 ∨ wt x.val = (n+t)/2) :
    False := by sorry

end
end ThreeWeight.General
