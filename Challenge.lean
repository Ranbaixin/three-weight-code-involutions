module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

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

/-- There are 210 ordered triples of coordinates which sum to zero on every word. -/
public theorem dual_triples_ordered (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) : ∑ k, pairCount C k = 210 := by
  sorry

/-- Every coordinate involution preserving the code fixes a position. -/
public theorem involution_fixes_coordinate (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) (p : Equiv.Perm Position)
    (hp : Preserves C p) (h₂ : ∀ i, p (p i) = i) : ∃ i, p i = i := by
  sorry

/-- Uniform even cycles include the candidate cycle types 12⁴ and 8⁶. -/
public theorem uniform_even_cycles_excluded (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) (p : Equiv.Perm Position)
    (hp : Preserves C p) (m : ℕ) (positive : 0 < m) :
    ¬ ∀ i : Position, Function.minimalPeriod p i = 2 * m := by
  sorry

end ThreeWeight
