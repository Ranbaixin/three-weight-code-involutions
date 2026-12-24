module
public import Puncture17Moment
import Mathlib.Data.Fin.Tuple.Basic

/-! The binary [17,9,≥5] residual always contains the all-ones word
and at least 68 different words of weight six. -/
@[expose] public section
namespace ThreeWeight.General.Base17
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

private theorem even_of_sum {n : ℕ} (x : Fin n → ZMod 2) (h : ∑ i, x i = 0) :
    2 ∣ wt x := by
  rw [← ZMod.natCast_eq_zero_iff,wt,← sum_boole]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro i _
  exact (by decide : ∀ a : ZMod 2, (if a ≠ 0 then (1:ZMod 2) else 0) = a) _

private def extend (C : Space 17) : C →ₗ[ZMod 2] (Fin 18 → ZMod 2) where
  toFun x := Fin.snoc (α := fun _ => ZMod 2) x.val (∑ i, x.val i)
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Pi.add_apply,Fin.snoc_last,Submodule.coe_add,sum_add_distrib]
    · simp
  map_smul' a x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Pi.smul_apply,Fin.snoc_last,Submodule.coe_smul,smul_eq_mul,mul_sum]
      rfl
    · simp

private theorem full (C : Space 17) (hd : ∀ x : C, x ≠ 0 → 5 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 9) : ∃ x : C, wt x.val = 17 := by
  let f := extend C
  have weight (x : C) : wt (f x) = wt x.val + (if ∑ i, x.val i ≠ 0 then 1 else 0) := by
    simp only [wt,card_filter]
    rw [Fin.sum_univ_castSucc]
    simp only [f,extend,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_last,Fin.snoc_castSucc]
  have even (x : C) : 2 ∣ wt (f x) := by
    apply even_of_sum
    rw [Fin.sum_univ_castSucc]
    simp only [f,extend,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_last,Fin.snoc_castSucc]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  have dist (x : C) (hx : x ≠ 0) : 6 ≤ wt (f x) := by
    have e := even x
    have w := weight x
    have a := hd x hx
    omega
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    have h := dist x hn
    simp [hx,wt] at h
  have he (y : f.range) : 2 ∣ wt y.val := by
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp y.property
    rw [← hx]
    exact even x
  have hm (y : f.range) (hy : y ≠ 0) : 6 ≤ wt y.val := by
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp y.property
    rw [← hx]
    exact dist x (by rintro rfl; exact hy (Subtype.ext (hx.symm.trans (map_zero _))))
  obtain ⟨y,hy⟩ := even18 f.range he hm ((LinearMap.finrank_range_of_inj inj).trans hk)
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp y.property
  rw [← hx,weight] at hy
  have hi : wt x.val ≤ 17 := (card_filter_le _ _).trans (by simp)
  exact ⟨x,by split_ifs at hy <;> omega⟩

private theorem six (C : Space 17) (hd : ∀ x : C, x ≠ 0 → 5 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 9) [Fintype C] :
    68 ≤ (univ.filter fun x : C => wt x.val = 6).card := by
  let p : C →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ∑ i, x.val i
      map_add' := fun _ _ => by simp [sum_add_distrib]
      map_smul' := fun a x => by simp [mul_sum] }
  let f := C.subtype.comp p.ker.subtype
  have inj : Function.Injective f := C.subtype_injective.comp p.ker.subtype_injective
  have rank : 8 ≤ Module.finrank (ZMod 2) f.range := by
    rw [LinearMap.finrank_range_of_inj inj]
    have a := p.finrank_range_add_finrank_ker
    have b := p.range.finrank_le
    rw [Module.finrank_self] at b
    omega
  have sub : f.range ≤ C := by
    rintro _ ⟨x,rfl⟩
    exact x.val.property
  let j : f.range → C := fun y => ⟨y.val,sub y.property⟩
  have ji : Function.Injective j := fun _ _ h =>
    Subtype.ext (congrArg (fun x : C => x.val) h)
  have he (y : f.range) : 2 ∣ wt y.val := by
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp y.property
    rw [← hx]
    exact even_of_sum _ (LinearMap.mem_ker.mp x.property)
  have hm (y : f.range) (hy : y ≠ 0) : 6 ≤ wt y.val := by
    have a : 5 ≤ wt y.val := hd (j y) (fun h => hy (ji h))
    have b := he y
    omega
  let : Fintype f.range := Fintype.ofFinite _
  have count := (even17 f.range he hm rank).2
  refine count.symm.le.trans (card_le_card_of_injOn j ?_ ji.injOn)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩

theorem residual (C : Space 17) (hd : ∀ x : C, x ≠ 0 → 5 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 9) [Fintype C] :
    (∃ x : C, wt x.val = 17) ∧ 68 ≤ (Finset.univ.filter fun x : C => wt x.val = 6).card :=
  ⟨full C hd hk,six C hd hk⟩

end
end ThreeWeight.General.Base17
