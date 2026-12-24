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
theorem noProjective43 (C : Submodule (ZMod 2) (Fin 43 → ZMod 2))
    (dim : Module.finrank (ZMod 2) C = 7)
    (nz : ∀ i : Fin 43, ∃ x : C, x.val i ≠ 0)
    (sep : ∀ i j : Fin 43, i ≠ j → ∃ x : C, x.val i ≠ x.val j)
    (w : ∀ x : C, x ≠ 0 → let k := (univ.filter (fun i => x.val i ≠ 0)).card; k = 20 ∨ k = 24 ∨ k = 28) : False := by sorry

theorem lineMaximum :
    IsGreatest {k : ℕ | ∃ C : Code, Module.finrank (ZMod 2) C = 8 ∧ AllowedWeights C ∧
      ∃ (a b : Position) (S : Finset Position), S.card = k ∧
        ∀ x : C, x.val b = x.val a →
          ∀ j ∈ S, x.val j = x.val a} 4 := by sorry
