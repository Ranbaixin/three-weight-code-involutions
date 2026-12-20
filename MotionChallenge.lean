module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

/- Frozen comparison side only. No solution module imports this file. -/
@[expose] public section
namespace ThreeWeight
open scoped Classical
abbrev Position := Fin 48
abbrev Word := Position → ZMod 2
abbrev Code := Submodule (ZMod 2) Word

def weight (x : Word) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card
def FullSupport (C : Code) : Prop := ∀ i : Position, ∃ x : C, x.val i ≠ 0
def AllowedWeights (C : Code) : Prop :=
  ∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28
def Preserves (C : Code) (p : Equiv.Perm Position) : Prop :=
  ∀ x : C, (fun i => x.val (p i)) ∈ C

def fixedSubcode (C : Code) (p : Equiv.Perm Position) : Submodule (ZMod 2) C where
  carrier := {x | ∀ i, x.val (p i) = x.val i}
  zero_mem' _ := rfl
  add_mem' {_ _} hx hy i := congrArg₂ (· + ·) (hx i) (hy i)
  smul_mem' a _ hx i := congrArg (a * ·) (hx i)

def motion (p : Equiv.Perm Position) : ℕ := (Finset.univ.filter (fun i => p i ≠ i)).card

theorem large_motion {C : Code} {p : Equiv.Perm Position}
    (dim : Module.finrank (ZMod 2) C = 9)
    (hw : AllowedWeights C) (hp : Preserves C p) :
    Module.finrank (ZMod 2) (fixedSubcode C p) = 9 ∨
      (Module.finrank (ZMod 2) (fixedSubcode C p) ≤ 6 ∧ 35 ≤ motion p) := by sorry

end ThreeWeight
