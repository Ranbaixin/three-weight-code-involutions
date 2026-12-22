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

open ThreeWeight Finset
open scoped Classical
theorem collisionExtrema :
    (∀ (C : Code) [Fintype C] (_d : Module.finrank (ZMod 2) C = 8)
      (_w : ∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28),
      (∑ i : Fin 48, ∑ j : Fin 48, if i < j ∧ (∀ x : C, x.val i = x.val j)
        then (1:ℤ) else 0) ≤ 4 ∧ 67 ≤ (univ.filter fun x : C => weight x.val = 24).card) ∧
    ∃ C : Code, Module.finrank (ZMod 2) C = 8 ∧ FullSupport C ∧
      (∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28) ∧
      (∑ i : Fin 48, ∑ j : Fin 48, if i < j ∧ (∀ x : C, x.val i = x.val j)
        then (1:ℤ) else 0) = 4 ∧
      ∀ [Fintype C], (univ.filter fun x : C => weight x.val = 24).card = 67 := by sorry
