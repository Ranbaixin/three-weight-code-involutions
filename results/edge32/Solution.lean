module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Powerset
public import Edge32

/- Each proof is a direct application of the corresponding original Edge32 theorem. -/
@[expose] public section
namespace ThreeWeight.Edge32Comparison
open Finset
open scoped Classical
noncomputable section

abbrev Word := Fin 32 → ZMod 2
abbrev Code := Submodule (ZMod 2) Word

def weight (v : Word) : ℕ := (univ.filter fun i => v i ≠ 0).card

def count (C : Code) (j : ℕ) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => weight x.val = j).card

def prescribed (j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 12 then 150 else if j = 13 then 160 else
  if j = 16 then 271 else if j = 17 then 256 else if j = 20 then 90 else
  if j = 21 then 96 else 0

def spectrum (C : Code) : Prop := ∀ j : ℕ, count C j = prescribed j

def distanceCondition (C : Code) : Prop :=
  ∀ x : C, x ≠ 0 → 12 ≤ weight x.val

def extendsToEleven (C : Code) : Prop :=
  ∃ D : Code, distanceCondition D ∧ Module.finrank (ZMod 2) D = 11 ∧ C ≤ D

def meetsEach (C : Code) (s : Finset (Fin 32)) : Prop :=
  ∀ x : C, weight x.val = 20 → ∃ i ∈ s, x.val i ≠ 0

def fourCount (C : Code) : ℕ :=
  ((powersetCard 4 (univ : Finset (Fin 32))).filter (meetsEach C)).card

def distanceEleven (C : Code) (y : Word) : Prop :=
  (∀ x : C, 11 ≤ weight (x.val + y)) ∧ ∃ x : C, weight (x.val + y) = 11

def witness (C : Code) : Prop :=
  distanceCondition C ∧ Module.finrank (ZMod 2) C = 10 ∧
    ((∀ i : Fin 32, ∃ x : C, x.val i ≠ 0) ∧
     (∀ i j : Fin 32, i ≠ j → ∃ x : C, x.val i ≠ x.val j)) ∧
    (∃ x : C, weight x.val = 12) ∧ spectrum C ∧ fourCount C = 10085 ∧
    ¬ extendsToEleven C ∧
    ((∀ y : Word, ∃ x : C, weight (x.val + y) ≤ 11) ∧ ∃ y : Word, distanceEleven C y) ∧
    distanceEleven C (fun _ => 1)

def equivalent (C E : Code) : Prop :=
  ∃ p : Equiv.Perm (Fin 32), ∀ v : Word, v ∈ C ↔ (fun i => v (p i)) ∈ E

theorem collision :
    ∃ C E : Code,
      witness C ∧ witness E ∧
      (∀ j : ℕ, count C j = count E j) ∧
      fourCount C = 10085 ∧ fourCount E = 10085 ∧
      ¬ equivalent C E :=
  ThreeWeight.General.Edge32.collision

theorem sharp :
    (∀ C : Code, distanceCondition C → Module.finrank (ZMod 2) C = 10 → ¬ extendsToEleven C →
      ∀ y : Word, ∃ x : C, weight (x.val + y) ≤ 11) ∧
    ∃ C E : Code, witness C ∧ witness E ∧ ¬ equivalent C E :=
  ThreeWeight.General.Edge32.sharp

theorem maximal_of_spectrum {C : Code} (hd : distanceCondition C)
    (hk : Module.finrank (ZMod 2) C = 10) (s : spectrum C) :
    ∀ D : Code, distanceCondition D → C ≤ D → D = C :=
  ThreeWeight.General.Edge32.maximal_of_spectrum (C := C) hd hk s

end
end ThreeWeight.Edge32Comparison
