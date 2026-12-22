module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-! Binary linear codes in their coordinate space, with coordinate actions by pullback. -/

@[expose] public section
namespace ThreeWeight

open Finset
open scoped Classical

abbrev Position := Fin 48
abbrev Word := Position → ZMod 2
abbrev Code := Submodule (ZMod 2) Word

def weight (x : Word) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

/-- Each coordinate occurs in the support of at least one codeword. -/
def FullSupport (C : Code) : Prop := ∀ i : Position, ∃ x : C, x.val i ≠ 0

def AllowedWeights (C : Code) : Prop :=
  ∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28


end ThreeWeight

namespace ThreeWeight

theorem maximum_self_complementary_arbitrary :
    IsGreatest {k : ℕ | ∃ C : Code, (1 : Word) ∈ C ∧
      (∀ x ∈ C, x ≠ 0 → 20 ≤ weight x ∧ 4 ∣ weight x) ∧
      Module.finrank (ZMod 2) C = k} 9 := by sorry

end ThreeWeight
