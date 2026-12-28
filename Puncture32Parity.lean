module
public import Universal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Basic

/-! Quotient counting and parity extension for binary residual codes. -/
@[expose] public section
namespace ThreeWeight.General.Parent32
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


/-- If there are more k-subsets of coordinate positions than cosets,
two incidence vectors differ by a nonzero even word of weight at most 2k.
No minimum-distance hypothesis is needed. -/
theorem even_collision {n k : ℕ} (R : Space n)
    (hc : 2 ^ (n - Module.finrank (ZMod 2) R) < n.choose k) :
    ∃ v : R, v ≠ 0 ∧ 2 ∣ wt v.val ∧ wt v.val ≤ 2*k := by
  let B := powersetCard k (univ : Finset (Fin n))
  let F := Fin n → ZMod 2
  let inc (s : Finset (Fin n)) : F := fun i => if i ∈ s then 1 else 0
  have wi (s : B) : wt (inc s.val) = k := by
    simpa [inc,wt] using (mem_powersetCard.mp s.property).2
  have inj : Function.Injective inc := by
    intro s t h
    ext i
    simpa [inc] using (show inc s i ≠ 0 ↔ inc t i ≠ 0 by rw [h])
  let : Fintype (F ⧸ R) := Fintype.ofFinite _
  have hcard : Fintype.card (F ⧸ R) < Fintype.card B := by
    have hq := R.finrank_quotient_add_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at hq
    have hs : Module.finrank (ZMod 2) (F ⧸ R) = n - Module.finrank (ZMod 2) R :=
      Nat.eq_sub_of_add_eq hq
    rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,hs]
    simpa only [B,card_powersetCard,card_univ,Fintype.card_fin] using hc
  obtain ⟨s,t,hst,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s : B => R.mkQ (inc s.val)) hcard
  have hm : inc s.val - inc t.val ∈ R := (Submodule.Quotient.eq R).mp e
  let v : R := ⟨_, hm⟩
  have nv : v ≠ 0 := by
    intro h
    have eq : inc s.val - inc t.val = 0 := congrArg Subtype.val h
    exact hst (Subtype.ext (inj (sub_eq_zero.mp eq)))
  have id : wt (inc s.val) + wt (inc t.val) = wt v.val +
      2 * ((univ.filter fun i => inc s.val i ≠ 0).filter fun i => inc t.val i ≠ 0).card := by
    simp only [wt,card_filter,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact (by decide : ∀ a b : ZMod 2, (if a ≠ 0 then 1 else 0) +
      (if b ≠ 0 then 1 else 0) = (if a-b ≠ 0 then 1 else 0) +
      2 * (if a ≠ 0 then (if b ≠ 0 then 1 else 0) else 0)) (inc s.val i) (inc t.val i)
  rw [wi,wi] at id
  exact ⟨v,nv,by omega,by omega⟩

private def addParity {n : ℕ} (R : Space n) (p : Fin 18 → Fin n) :
    R →ₗ[ZMod 2] (Fin 19 → ZMod 2) where
  toFun x := Fin.snoc (α := fun _ => ZMod 2) (fun i => x.val (p i)) (∑ i, x.val (p i))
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

/-- If selecting 18 coordinates retains weight at least five for every
nonzero word, an overall parity coordinate gives distance at least six. -/
theorem parity19 {n : ℕ} (R : Space n) (p : Fin 18 → Fin n)
    (h : ∀ x : R, x ≠ 0 → 5 ≤ wt (fun i => x.val (p i)))
    (hk : Module.finrank (ZMod 2) R = 10) :
    ∃ C : Space 19, (∀ x : C, 2 ∣ wt x.val) ∧
      (∀ x : C, x ≠ 0 → 6 ≤ wt x.val) ∧ Module.finrank (ZMod 2) C = 10 := by
  let f := addParity R p
  have weight (x : R) : wt (f x) = wt (fun i => x.val (p i)) +
      (if ∑ i, x.val (p i) ≠ 0 then 1 else 0) := by
    simp only [wt,card_filter]
    rw [Fin.sum_univ_castSucc]
    simp only [f,addParity,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_last,Fin.snoc_castSucc]
  have even (x : R) : 2 ∣ wt (f x) := by
    have zero : ∑ i, f x i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [f,addParity,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_last,Fin.snoc_castSucc]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) _
    rw [← ZMod.natCast_eq_zero_iff,wt,← sum_boole]
    refine Eq.trans ?_ zero
    apply sum_congr rfl
    intro i _
    exact (by decide : ∀ a : ZMod 2, (if a ≠ 0 then (1:ZMod 2) else 0) = a) _
  have low (x : R) (hx : x ≠ 0) : 6 ≤ wt (f x) := by
    have ev := even x
    have wm := weight x
    have lo := h x hx
    omega
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    have := low x hn
    simp [hx,wt] at this
  refine ⟨f.range,?_,?_,(LinearMap.finrank_range_of_inj inj).trans hk⟩
  · intro x
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp x.property
    rw [← hy]
    exact even y
  · intro x hx
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp x.property
    rw [← hy]
    exact low y (by rintro rfl; exact hx (Subtype.ext (hy.symm.trans (map_zero _))))

end
end ThreeWeight.General.Parent32
