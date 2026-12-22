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

def Preserves (C : Code) (p : Equiv.Perm Position) : Prop :=
  ∀ x : C, (fun i => x.val (p i)) ∈ C

/-- The three coordinate functionals sum to zero on the code. -/
def Triple (C : Code) (i j k : Position) : Prop :=
  ∀ x : C, x.val i + x.val j + x.val k = 0

noncomputable def indicator (C : Code) (i j k : Position) : ℤ := if Triple C i j k then 1 else 0

noncomputable def pairCount (C : Code) (k : Position) : ℤ := ∑ i, ∑ j, indicator C i j k

end ThreeWeight
