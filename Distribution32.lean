module
public import PairRigidity
public import Sharp32
import all Moments
import all Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two weight enumerators at length 32 and dimension ten. -/
@[expose] public section
namespace ThreeWeight.General.Sharp32
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def zeros (C : Space 32) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun i : Fin 32 => ∀ x : C, x.val i = 0).card

def countAt (C : Space 32) (t : ℕ) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = t).card

def Realizes (C : Space 32) (z a b c : ℕ) : Prop :=
  zeros C = z ∧ countAt C 12 = a ∧ countAt C 16 = b ∧ countAt C 20 = c

private theorem separate (C : Space 32) (hp : PairSumsDistinct C)
    (i j : Fin 32) (h : ∀ x : C, x.val i = x.val j) : i = j := by
  obtain ⟨k, ki, kj⟩ : ∃ k : Fin 32, k ≠ i ∧ k ≠ j := by
    by_cases a : i = 0 ∨ j = 0
    · by_cases b : i = 1 ∨ j = 1
      · exact ⟨2, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  rcases lt_or_gt_of_ne ki with r|r <;> rcases lt_or_gt_of_ne kj with s|s
  · exact (hp k i k j r s (fun x => by rw [h x])).2
  · exact (kj (hp k i j k r s (fun x => by rw [h x, add_comm])).1).elim
  · exact (ki (hp i k k j r s (fun x => by rw [h x, add_comm])).1.symm).elim
  · exact (hp i k j k r s (fun x => by rw [h x])).1

theorem spectrum (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    Realizes C 0 246 527 250 ∨ Realizes C 1 310 527 186 := by
  let : Fintype C := Fintype.ofFinite C
  have N : Fintype.card C = 1024 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hk, ZMod.card]
    decide
  have sep := separate C ((length32_pair_criterion C hw).mp hk)
  have hz : zeros C ≤ 1 := by
    unfold zeros
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    exact sep i j fun x => ((mem_filter.mp hi).2 x).trans ((mem_filter.mp hj).2 x).symm
  have one : ∑ x : C, F C x = 1024 * (zeros C : ℤ) := by
    have term (i : Fin 32) : ∑ x : C, sign (x.val i) =
        if ∀ x : C, x.val i = 0 then (1024:ℤ) else 0 := by
      simpa only [N, Nat.cast_ofNat, col, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using orthogonal (col C i)
    unfold F
    rw [sum_comm]
    simp only [term, ← sum_filter, sum_const, nsmul_eq_mul, zeros, mul_comm]
  have two : ∑ x : C, F C x ^ 2 = 32768 := by
    have term (i j : Fin 32) : ∑ x : C, sign (x.val i) * sign (x.val j) =
        if i = j then (1024:ℤ) else 0 := by
      have eq : (∀ x : C, (col C i + col C j) x = 0) ↔ i = j := by
        have bit : ∀ u v : ZMod 2, u+v=0 ↔ u=v := by decide
        simp only [AddMonoidHom.add_apply, bit]
        exact ⟨sep i j, by rintro rfl x; rfl⟩
      have e := orthogonal (col C i + col C j)
      simp only [eq,N] at e
      simpa only [AddMonoidHom.add_apply, sign_add, col, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_ofNat] using e
    simp only [F, sq, sum_mul, mul_sum]
    rw [sum_comm]
    have aux (i : Fin 32) : ∑ x : C, ∑ j : Fin 32, sign (x.val j) * sign (x.val i) = 1024 := by
      rw [sum_comm]
      simp [term]
    simp [aux]
  let g (t : ℕ) (x : C) : ℤ := if wt x.val = t then 1 else 0
  have gc (t : ℕ) : (∑ x : C, g t x) = (countAt C t : ℤ) := by
    simp [g, countAt]
  have wtrow (x : C) : F C x = 8 * g 12 x - 8 * g 20 x + (if x = 0 then 32 else 0) := by
    rw [F_eq]
    by_cases h : x = 0
    · subst x; simp [g, wt]
    rcases hw x h with h'|h'|h' <;> norm_num [g,h,h']
  have sqrow (x : C) : F C x ^ 2 = 64 * (g 12 x + g 20 x) + (if x = 0 then 1024 else 0) := by
    rw [F_eq]
    by_cases h : x = 0
    · subst x; simp [g, wt]
    rcases hw x h with h'|h'|h' <;> norm_num [g,h,h']
  have total (x : C) : g 12 x + g 16 x + g 20 x = (if x = 0 then 0 else 1) := by
    by_cases h : x = 0
    · subst x; simp [g, wt]
    rcases hw x h with h'|h'|h' <;> norm_num [g,h,h']
  have tot := sum_congr (s₁:=univ) rfl (fun x _ => total x)
  simp only [wtrow, sum_add_distrib, sum_sub_distrib, ← mul_sum, gc] at one
  simp only [sqrow, sum_add_distrib, ← mul_sum, gc] at two
  simp only [sum_add_distrib, gc, show ∀ x : C, (if x = 0 then (0:ℤ) else 1) =
    1 - (if x = 0 then 1 else 0) from fun x => by split <;> simp, sum_sub_distrib] at tot
  simp [N] at one two tot
  unfold Realizes
  omega

private def shift (C : Space 32) : C →ₗ[ZMod 2] (Fin 32 → ZMod 2) where
  toFun x := fun i => x.val i + x.val 0
  map_add' x y := by
    ext i
    change x.val i + y.val i + (x.val 0 + y.val 0) = x.val i + x.val 0 + (y.val i + y.val 0)
    abel
  map_smul' a x := by
    ext i
    exact (mul_add a (x.val i) (x.val 0)).symm

private theorem shift_allowed (C : Space 32) (hw : Allowed C) (x : C) (hx : x ≠ 0) :
    wt (shift C x) = 12 ∨ wt (shift C x) = 16 ∨ wt (shift C x) = 20 := by
  let y : LinearMap.range (shift C) := ⟨_,x,rfl⟩
  have e : F _ y = F C x * sign (x.val 0) := by
    change (∑ i, sign (x.val i + x.val 0)) = _ * _
    simp only [sign_add, F, sum_mul]
  rw [F_eq, F_eq] at e
  change (32:ℤ) - 2 * wt (shift C x) = (32 - 2 * wt x.val) * sign (x.val 0) at e
  unfold sign at e
  split at e <;> rcases hw x hx with h|h|h <;> omega

theorem both :
    (∃ C : Space 32, Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧ Realizes C 0 246 527 250) ∧
    (∃ C : Space 32, Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧ Realizes C 1 310 527 186) := by
  obtain ⟨C, hw, hk, hproj, _⟩ := optimal.2
  constructor
  · refine ⟨C, hw, hk, (spectrum C hw hk).resolve_right ?_⟩
    intro h
    have z : zeros C = 0 := by
      let : Fintype C := Fintype.ofFinite C
      unfold zeros
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨x, hx⟩ := hproj.1 i
      exact hx ((mem_filter.mp hi).2 x)
    exact Nat.zero_ne_one (z.symm.trans h.1)
  · have inj : Function.Injective (shift C) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x ex
      by_contra h
      have w := shift_allowed C hw x h
      simp [ex, wt] at w
    have hwd : Allowed (shift C).range := by
      rintro ⟨_, x, rfl⟩ h
      exact shift_allowed C hw x (by intro he; subst x; exact h (Subtype.ext (map_zero _)))
    have hkd : Module.finrank (ZMod 2) (shift C).range = 10 := by
      rw [LinearMap.finrank_range_of_inj inj, hk]
    refine ⟨_, hwd, hkd, (spectrum _ hwd hkd).resolve_left ?_⟩
    intro h
    have z : 0 < zeros (shift C).range := by
      let : Fintype (shift C).range := Fintype.ofFinite _
      unfold zeros
      apply Finset.card_pos.mpr
      refine ⟨0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rintro ⟨_, x, rfl⟩
      exact (show ∀ a : ZMod 2, a + a = 0 by decide) (x.val 0)
    exact Nat.ne_of_gt z h.1

end
end ThreeWeight.General.Sharp32
