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

def RealizesThree (C : Code) : Prop :=
  ∀ w : ℕ, w = 20 ∨ w = 24 ∨ w = 28 → ∃ x : C, weight x.val = w


end ThreeWeight

namespace ThreeWeight

theorem maximum_arbitrary_columns :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ Module.finrank (ZMod 2) C = k} 8 :=
  by sorry

theorem arbitrary_dimension_bound (C : Code) (hw : AllowedWeights C) :
    Module.finrank (ZMod 2) C ≤ 8 := by sorry

theorem maximum_arbitrary_three :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 := by sorry

end ThreeWeight
