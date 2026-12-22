module

public import Four
import all Energy
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-! A full-support extremizer for the column pair bound. -/
@[expose] public section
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

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private theorem weights : ∀ x : Message, x ≠ 0 →
    weight (encode x) = 20 ∨ weight (encode x) = 24 ∨ weight (encode x) = 28 := by decide +kernel

private theorem inj : Function.Injective generator := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have w := weights x h
  change encode x = 0 at hx
  simp [hx, weight] at w

theorem spec :
    Module.finrank (ZMod 2) generator.range = 8 ∧ FullSupport generator.range ∧
    AllowedWeights generator.range := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun]
  · have h : ∀ i : Position, ∃ x : Message, encode x i ≠ 0 := by decide +kernel
    intro i
    obtain ⟨x,hx⟩ := h i
    exact ⟨⟨_,x,rfl⟩,hx⟩
  · rintro ⟨_, x, rfl⟩ h
    exact weights x (by intro he; subst x; exact h (Subtype.ext (map_zero _)))

open Finset PairEnergy
open scoped Classical
noncomputable section
private theorem large : 4 ≤ count generator.range 0 := by
  let C := generator.range
  let f (i j : Position) := if i < j ∧ col C i + col C j = 0 then (1:ℤ) else 0
  have nonneg (i j : Position) : 0 ≤ f i j := by unfold f; split <;> decide
  let s : Finset Position := {0,2,4,6}
  have row (i : Position) (hi : i ∈ s) : (1:ℤ) ≤ ∑ j, f i j := by
    have rel : ∀ k ∈ s, k < k+1 ∧ ∀ r, rows r k = rows r (k+1) := by decide +kernel
    have ok : col C i + col C (i+1) = 0 := by
      apply AddMonoidHom.ext
      rintro ⟨_, x, rfl⟩
      change encode x i + encode x (i+1) = 0
      simp only [encode,Pi.add_apply,Pi.smul_apply,(rel i hi).2]
      exact (by decide : ∀ u : ZMod 2, u+u=0) _
    have eq : f i (i+1) = 1 := ite_eq_left ⟨(rel i hi).1,ok⟩
    exact eq.ge.trans (single_le_sum (f:=f i) (fun j _ => nonneg i j) (mem_univ _))
  have t : (∑ _i ∈ s, (1:ℤ)) = 4 := by decide +kernel
  exact t.ge.trans ((sum_le_sum row).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ s) (fun i _ _ => sum_nonneg (fun j _ => nonneg i j))))

theorem attain (C : Code) [Fintype C] (eq : C = generator.range) :
    (∑ i : Position, ∑ j : Position, if i < j ∧ (∀ x : C, x.val i = x.val j)
      then (1:ℤ) else 0) = 4 ∧
    (univ.filter fun x : C => weight x.val = 24).card = 67 := by
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have dim : Module.finrank (ZMod 2) C = 8 := eq.symm ▸ spec.1
  have hw : AllowedWeights C := eq.symm ▸ spec.2.2
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),dim,ZMod.card]
    decide
  have p : count C 0 = 4 := le_antisymm (equal_pairs_le_four C dim hw) (by rw [eq]; exact large)
  have z := central C size hw
  refine ⟨?_,by omega⟩
  have e (i j) : col C i + col C j = 0 ↔ ∀ x : C, x.val i = x.val j := by
    constructor
    · intro t x
      exact (by decide : ∀ a b : ZMod 2, a+b=0 → a=b) _ _ (DFunLike.congr_fun t x)
    · intro l
      apply AddMonoidHom.ext
      intro x
      change x.val i + x.val j = 0
      rw [l x]
      exact (by decide : ∀ a : ZMod 2, a+a=0) _
  simpa only [count,e] using p
end
end ThreeWeight.Sharp
