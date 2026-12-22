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
namespace Flat48
open ThreeWeight Finset Module
open scoped Classical
noncomputable section

/-- Coverage counts positions. The affine offset and the spanning forms need not be columns. -/
def Covered (C : Code) (a : C →ₗ[ZMod 2] ZMod 2) (f : Fin 3 → C →ₗ[ZMod 2] ZMod 2)
    (S : Finset Position) : Prop :=
  ∀ j ∈ S, ∃ v : Fin 3 → ZMod 2, ∀ x : C, x.val j = a x + ∑ i, v i * f i x

theorem bound (C : Code) (d : finrank (ZMod 2) C = 8) (hw : AllowedWeights C)
    (a : C →ₗ[ZMod 2] ZMod 2) (f : Fin 3 → C →ₗ[ZMod 2] ZMod 2) (S : Finset Position)
    (h : Covered C a f S) : S.card ≤ 8 := by sorry

theorem sharp :
    ∃ C : Code, finrank (ZMod 2) C = 8 ∧ FullSupport C ∧ AllowedWeights C ∧
      ∃ (a : C →ₗ[ZMod 2] ZMod 2) (f : Fin 3 → C →ₗ[ZMod 2] ZMod 2) (S : Finset Position),
        Covered C a f S ∧ S.card = 8 := by sorry

end
end Flat48
