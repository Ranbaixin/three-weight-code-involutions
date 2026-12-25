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

namespace Triple48
open ThreeWeight Finset
open scoped Classical
noncomputable section
def label (C : Code) (i : Position) : C →+ ZMod 2 where
  toFun v := v.val i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem totals (C : Code) (u : C →+ ZMod 2) (d : Module.finrank (ZMod 2) C = 8)
    (hw : AllowedWeights C) :
    let m := ∑ i, if label C i = u then (1:ℤ) else 0
    let p := ∑ i, ∑ j, if i < j ∧ label C i + label C j = 0 then (1:ℤ) else 0
    let hit := fun i j k => if label C i + label C j + label C k = u then (1:ℤ) else 0
    (∑ i, ∑ j, ∑ k, hit i j k) = 420+64*m ∧
    6*(∑ i, ∑ j, ∑ k, if i<j ∧ j<k ∧ label C i ≠ u ∧ label C j ≠ u ∧ label C k ≠ u
       then hit i j k else 0) = 420-80*m-6*m*p+2*m^3 := by sorry
end
end Triple48
