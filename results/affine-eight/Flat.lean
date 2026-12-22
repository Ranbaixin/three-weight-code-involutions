module
public import Energy
import all Moments
import Mathlib.Tactic.Linarith
@[expose] public section
namespace ThreeWeight.PairEnergy
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable (C : Code) [Fintype C] (a : Label C)

private def freq (b : Label C) : ℤ :=
  ∑ i, if col C i = b then (1:ℤ) else 0

private def loss (x : C) := 8 + (if x=0 then (40:ℤ) else 0) -
  sign (a x) * signedWeight x.val

omit [Fintype C] in
private theorem nonneg (hw : AllowedWeights C) (x : C) : 0 ≤ loss C a x := by
  unfold loss
  rw [signed_eq]
  by_cases h : x=0
  · subst x; simp [weight,sign]
  rw [ite_eq_right h]
  rcases hw x h with j|j|j <;> rw [j] <;> unfold sign <;> split <;> norm_num

private theorem coef (size : Fintype.card C=32) (b : Label C) :
    ∑ x : C, sign (b x) * loss C a x =
      (if b=0 then 256 else 0) + 40 - 32 * freq C (a+b) := by
  have orth (l : Label C) : ∑ x, sign (l x) = if l=0 then (32:ℤ) else 0 := by
    have eq : (∀ x, l x = 0) ↔ l = 0 := ⟨fun h => AddMonoidHom.ext h, by rintro rfl; intro; rfl⟩
    simp only [orthogonal,eq,size]; norm_num
  have at0 : ∑ x : C, sign (b x) * (if x=0 then (40:ℤ) else 0) = 40 := by
    simp [mul_ite,sign]
  have sw : ∑ x : C, sign (b x) * (sign (a x) * signedWeight x.val) =
      32 * freq C (a+b) := by
    unfold signedWeight freq
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have l : col C i + (a+b) = 0 ↔ col C i = a+b := by
      constructor
      · intro h
        exact AddMonoidHom.ext fun x => (by decide : ∀ u v : ZMod 2, u+v=0 → u=v)
          _ _ (DFunLike.congr_fun h x)
      · intro h
        rw [h]
        exact AddMonoidHom.ext fun x => (by decide : ∀ u : ZMod 2, u+u=0) _
    rw [← show (if col C i = a+b then (1:ℤ) else 0)*32 =
        32 * (if col C i = a+b then (1:ℤ) else 0) from mul_comm _ _]
    have q := orth (col C i + (a+b))
    rw [l] at q
    convert q using 1
    · apply sum_congr rfl
      intro x _
      change _ = sign (x.val i + (a x + b x))
      rw [sign_add,sign_add]; ring
    · split <;> norm_num
  unfold loss
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [at0,sw,← sum_mul,orth]
  split <;> ring

/-- In every five-dimensional subcode, at most eight positions restrict
to the same functional. This includes the zero functional. -/
theorem fiber_bound (size : Fintype.card C=32) (hw : AllowedWeights C) :
    (univ.filter fun i => col C i = a).card ≤ 8 := by
  have eq : freq C a = (univ.filter fun i => col C i = a).card := by
    simp [freq]
  have total := coef C a size 0
  simp [sign,eq] at total
  have lo := nonneg C a hw
  have h := sum_nonneg (s:=univ) (fun x _ => lo x)
  by_contra! big
  have eight : ∑ x, loss C a x = 8 := by omega
  have some : ∃ x, 0 < loss C a x := by
    by_contra! all
    have b := sum_nonpos (s:=univ) (fun x _ => all x)
    omega
  obtain ⟨x,pos⟩ := some
  have nz : x ≠ 0 := by
    intro l
    subst x
    simp [loss,signed_eq,weight,sign] at pos
  have nz' : ¬ ∀ i, x.val i = 0 := fun h => nz (Subtype.ext (funext h))
  obtain ⟨i,hi⟩ := Classical.not_forall.mp nz'
  let b := col C i
  have neq : b ≠ 0 := fun h => hi (DFunLike.congr_fun h x)
  have ub : ∑ y, sign (b y)*loss C a y < ∑ y, loss C a y := by
    apply sum_lt_sum
    · intro y _
      have p := lo y
      unfold sign; split <;> linarith
    · refine ⟨x,mem_univ _,?_⟩
      rw [show sign (b x) = -1 by change sign (x.val i) = -1; simp [sign,hi]]
      linarith
  have lb : ∑ y, -(loss C a y) ≤ ∑ y, sign (b y)*loss C a y := by
    apply sum_le_sum
    intro y _
    have p := lo y
    unfold sign; split <;> linarith
  rw [sum_neg_distrib] at lb
  have q := coef C a size b
  rw [ite_eq_right neq] at q
  omega
end
end ThreeWeight.PairEnergy
