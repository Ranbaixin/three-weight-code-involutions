module
public import CodeSpec
@[expose] public section
open ThreeWeight Finset
open scoped Classical
noncomputable section
namespace Scope
def label (C : Code) (i : Position) : C →+ ZMod 2 where
  toFun v := v.val i
  map_zero' := rfl
  map_add' _ _ := rfl
def K (n w j : ℕ) : ℤ := ∑ a ∈ range (j+1), (-1:ℤ)^a *
  (Nat.choose w a : ℤ) * (Nat.choose (n-w) (j-a) : ℤ)
def dual (z : ℕ) (a b c : ℤ) (j : ℕ) :=
  K (48-z) 0 j + a * K (48-z) 20 j + b * K (48-z) 24 j + c * K (48-z) 28 j
def admissible (z : ℕ) (p : ℤ) : Prop :=
  ∃ a b c : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c=255 ∧
    48+8*a-8*c=256*(z:ℤ) ∧ 48^2+64*a+64*c=256*(48+2*p) ∧
    (Nat.choose z 2 : ℤ) ≤ p ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 → 0 ≤ dual z a b c j ∧ 256 ∣ dual z a b c j
def pairs (C : Code) (t : C →+ ZMod 2) : ℤ :=
  ∑ i : Position, ∑ j : Position, if i < j ∧ label C i + label C j = t then 1 else 0
end Scope
end
