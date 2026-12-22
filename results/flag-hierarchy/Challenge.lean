module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fin.VecNotation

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
namespace ThreeWeight.Sharp

abbrev Message := Fin 8 → ZMod 2

def rows : Fin 8 → Word :=
  ![![1,1,0,0,1,1,1,1,1,1,0,1,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,1,1,1,1,1,1,1,1,0,0,1,1,0,1,1,1,0,1,0,0,1],
    ![1,1,1,1,0,0,1,1,1,1,0,1,1,0,1,1,1,0,0,1,1,0,1,0,1,0,1,0,1,1,1,0,1,0,0,0,1,0,0,1,0,1,0,1,0,1,0,1],
    ![0,0,0,0,0,0,1,1,0,0,0,0,0,1,0,1,0,0,1,0,1,1,1,1,0,0,0,1,0,1,0,1,0,0,1,1,1,0,1,0,1,0,0,1,0,1,0,1],
    ![0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,0,1,1,1,0,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,0,1,1],
    ![0,0,0,0,0,0,0,0,0,1,1,0,0,1,1,1,0,0,1,1,1,0,0,0,1,1,1,1,0,1,1,0,0,1,1,1,0,0,1,1,1,0,0,0,1,1,1,1],
    ![0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,0,0,0,0,0,1,1,1,1,1,1,1,0,0,0,1,1,1,1,1,0,0,0,0,0,1,1,1,1,1,1,1],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]

def encode (x : Message) : Word :=
  x 0 • rows 0 + x 1 • rows 1 + x 2 • rows 2 + x 3 • rows 3 +
  x 4 • rows 4 + x 5 • rows 5 + x 6 • rows 6 + x 7 • rows 7

def generator : Message →ₗ[ZMod 2] Word where
  toFun := encode
  map_add' x y := by
    simp only [encode, Pi.add_apply, add_smul]
    ac_rfl
  map_smul' a x := by simp only [encode, Pi.smul_apply, smul_add, smul_assoc, RingHom.id_apply]

end ThreeWeight.Sharp
namespace Flag48
open ThreeWeight ThreeWeight.Sharp Finset Module
open scoped Classical
noncomputable section
abbrev K := ZMod 2
abbrev C := generator.range
def D : Code := C ⊔ Submodule.span K {(1 : Word)}
def blank (U : Code) : Finset Position := univ.filter fun i => ∀ x : U, x.val i = 0
def support (U : Code) : ℕ := 48 - (blank U).card
def required (extra : Bool) (r : ℕ) : ℕ :=
  [0,20,30,35,38,40,42,if extra then 44 else 46,if extra then 46 else 48,48][r]?.getD 0


/-- Each member has the prescribed rank and support, minimal over all
    subcodes of that rank. The subcodes form one nested chain. -/
def Optimal (V : Code) (n : ℕ) (b : Bool) (F : ℕ → Code) : Prop :=
  Monotone F ∧ ∀ r ≤ n, F r ≤ V ∧ finrank (ZMod 2) (F r) = r ∧
    support (F r) = required b r ∧
    ∀ U : Code, U ≤ V → finrank (ZMod 2) U = r → required b r ≤ support U

/-- The fixed row code and its extension by the all-one vector realize
    both complete support hierarchies with a common flag through dimension six. -/
theorem two_flags :
    finrank (ZMod 2) C = 8 ∧ FullSupport C ∧ AllowedWeights C ∧
    finrank (ZMod 2) D = 9 ∧
    ∃ F G : ℕ → Code, Optimal C 8 false F ∧ Optimal D 9 true G ∧
      ∀ r ≤ 6, F r = G r := by sorry
end
end Flag48
