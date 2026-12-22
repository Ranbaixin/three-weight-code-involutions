module

public import FrameExample
public import Flat
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.VecNotation

@[expose] public section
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
    (h : Covered C a f S) : S.card ≤ 8 := by
  by_cases hp : S.Nonempty
  · obtain ⟨j₀,h₀⟩ := hp
    let L : C →ₗ[ZMod 2] (Fin 3 → ZMod 2) := LinearMap.pi f
    have n : finrank (ZMod 2) (Fin 5 → ZMod 2) ≤ finrank (ZMod 2) (LinearMap.ker L) := by
      have e := L.finrank_range_add_finrank_ker
      have b := L.range.finrank_le
      simp at b ⊢
      omega
    let : Module.Free (ZMod 2) (LinearMap.ker L) := Module.Free.of_divisionRing (ZMod 2) (LinearMap.ker L)
    obtain ⟨g,inj⟩ := finrank_le_iff_exists_linearMap.mp n
    let F := C.subtype.comp ((LinearMap.ker L).subtype.comp g)
    have inj' : Function.Injective F :=
      Subtype.val_injective.comp (Subtype.val_injective.comp inj)
    let D : Code := F.range
    let : Fintype D := Fintype.ofFinite D
    have sz : Fintype.card D = 32 := by
      have fd : finrank (ZMod 2) D = 5 := by
        change finrank (ZMod 2) F.range = 5
        rw [LinearMap.finrank_range_of_inj inj']
        simp
      rw [Module.card_eq_pow_finrank (K:=ZMod 2),fd,ZMod.card]
      decide
    have pass (x : D) : ∃ y : C, x.val = y.val ∧ ∀ j ∈ S, y.val j = a y := by
      obtain ⟨w,e⟩ := x.property
      refine ⟨(g w).val,e.symm,fun j hj => ?_⟩
      obtain ⟨v,hv⟩ := h j hj
      have z (i : Fin 3) : f i (g w).val = 0 :=
        congrFun (show L (g w).val = 0 from (g w).property) i
      simpa only [z, mul_zero, sum_const_zero, add_zero] using hv (g w).val
    have hd : AllowedWeights D := by
      intro x ne
      obtain ⟨y,e,_⟩ := pass x
      rw [e]
      apply hw y
      rintro rfl
      exact ne (Subtype.ext e)
    apply le_trans _ (PairEnergy.fiber_bound D (PairEnergy.col D j₀) sz hd)
    apply card_le_card
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,AddMonoidHom.ext fun x => ?_⟩
    obtain ⟨y,e,l⟩ := pass x
    change x.val j = x.val j₀
    rw [e,l j hj,l j₀ h₀]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hp]

private def coord (C : Code) (j : Position) : C →ₗ[ZMod 2] ZMod 2 where
  toFun x := x.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open ThreeWeight.Sharp
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

theorem sharp :
    ∃ C : Code, finrank (ZMod 2) C = 8 ∧ FullSupport C ∧ AllowedWeights C ∧
      ∃ (a : C →ₗ[ZMod 2] ZMod 2) (f : Fin 3 → C →ₗ[ZMod 2] ZMod 2) (S : Finset Position),
        Covered C a f S ∧ S.card = 8 := by
  let C := generator.range
  let a := coord C 0
  let f : Fin 3 → C →ₗ[ZMod 2] ZMod 2 := ![coord C 2 - a, coord C 4 - a, coord C 6 - a]
  let S : Finset Position := {0,1,2,3,4,5,6,7}
  refine ⟨C,spec.1,spec.2.1,spec.2.2,a,f,S,?_,by decide +kernel⟩
  intro j hj
  have pairs : ∀ i ∈ S, ∃ k : Position, (k=0 ∨ k=2 ∨ k=4 ∨ k=6) ∧
      ∀ r, rows r i = rows r k := by decide +kernel
  obtain ⟨k,hk,row⟩ := pairs j hj
  have same : ∀ x : C, x.val j = coord C k x := by
    rintro ⟨_,x,rfl⟩
    change encode x j = encode x k
    simp only [encode,Pi.add_apply,Pi.smul_apply,row]
  rcases hk with rfl|rfl|rfl|rfl
  · refine ⟨0,fun x => ?_⟩
    simp [same,a]
  · refine ⟨![1,0,0],fun x => ?_⟩
    rw [same]
    simp [Fin.sum_univ_succ,f]
  · refine ⟨![0,1,0],fun x => ?_⟩
    rw [same]
    simp [Fin.sum_univ_succ,f]
  · refine ⟨![0,0,1],fun x => ?_⟩
    rw [same]
    simp [Fin.sum_univ_succ,f]

end
end Flat48
