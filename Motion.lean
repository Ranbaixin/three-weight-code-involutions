module
public import Correlation
import all Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A lower bound on the number of moved coordinates without a cycle-type assumption. -/
@[expose] public section
namespace ThreeWeight
open Finset Bias
open scoped Classical

/-- The degree-three minimum-weight bound, expressed for signs and proved by differences. -/
theorem Bias.cubic_minimum {G : Type*} [AddCommGroup G] [Fintype G] {g : G → ℤ}
    (s : IsSign g) (z : g 0 = 1) (quad : ∀ u, IsQuad (diff g u)) :
    -3 * (Fintype.card G : ℤ) ≤ 4 * ∑ x, g x := by
  by_cases h : ∀ u x, diff g u x = diff g u 0
  · have ch (x y : G) : g (x+y) = g x * g y := by
      have e := h y x
      rw [diff, diff, zero_add, z, one_mul] at e
      rcases s x with a|a <;> rw [a] at e ⊢ <;> omega
    rcases char_sum g s ch with a|a <;> omega
  push Not at h
  obtain ⟨u,x,hx⟩ := h
  have t := (quad u).small (s.diff_sign u) x hx
  have term (y : G) : -1 - diff g u y ≤ g y + g (y+u) := by
    rcases s y with a|a <;> rcases s (y+u) with b|b <;> rw [diff,a,b] <;> decide
  have b := sum_le_sum (s := univ) fun y _ => term y
  have shift : ∑ y, g (y+u) = ∑ y, g y := Equiv.sum_comp (Equiv.addRight u) g
  rw [sum_add_distrib,shift,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at b
  omega

variable {C : Code} {p : Equiv.Perm Position}
local notation "Fix" => fixedSubcode C p

def motion (p : Equiv.Perm Position) : ℕ := (univ.filter (fun i => p i ≠ i)).card

private theorem bias_fixed [Fintype Fix] (hw : AllowedWeights C) :
    -3 * (Fintype.card Fix : ℤ) ≤ 4 * ∑ x : Fix, phase x.val := by
  apply Bias.cubic_minimum (g := fun x : Fix => phase x.val) (fun x => phase_pm x.val)
    (by simp [phase, weight])
  intro u v
  refine ⟨fun x => polar u.val v.val x.val, fun x => ?_, fun x y => polar_add _ _ _ _, ?_⟩
  · dsimp only [polar]; split <;> simp
  intro x
  change q u.val x.val * q u.val (x.val+v.val) =
    q u.val 0 * q u.val (0+v.val) * polar u.val v.val x.val
  rw [difference hw, difference hw]
  have h : polar u.val v.val 0 = 1 := by simp [polar, wt]
  rw [h,mul_one]

/-- The fixed subcode must have enough repeated coordinate functionals. -/
theorem fixed_motion_upper [Fintype Fix] (hw : AllowedWeights C) :
    (Fintype.card Fix : ℤ) * (motion p - 8 : ℤ) ≤ 2304 := by
  let m : ℤ := Fintype.card Fix
  let moved (i : Position) : ℤ := if p i ≠ i then 1 else 0
  have ms : ∑ i, moved i = motion p := by unfold moved motion; rw [sum_boole]
  let val (i : Position) : Fix →+ ZMod 2 :=
    { toFun := fun x => x.val.val i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have term (i j : Position) :
      m * ((if j = i then 1 else 0) + (if j = p i then moved i else 0)) ≤
      ∑ x : Fix, sign (x.val.val i) * sign (x.val.val j) := by
    have t := orthogonal (G := ↥Fix) (val i + val j)
    change (∑ x : Fix, sign (x.val.val i + x.val.val j)) =
      if ∀ x : Fix, x.val.val i + x.val.val j = 0 then m else 0 at t
    have zero : ∀ a b : ZMod 2, a+b=0 ↔ a=b := by decide
    simp only [sign_add,zero] at t
    rw [t]
    by_cases h : j = i
    · subst j
      by_cases a : p i = i <;> simp [moved,a,Ne.symm]
    by_cases a : j = p i
    · subst j
      have he (x : Fix) : x.val.val i = x.val.val (p i) := (x.property i).symm
      simp [he,h,moved]
    simp only [ite_eq_right h,ite_eq_right a,add_zero,mul_zero]
    split <;> simp [m]
  have row (x : Fix) : (signedWeight x.val.val)^2 =
      32 - 32 * phase x.val + if x = 0 then 2304 else 0 := by
    by_cases h : x = 0
    · subst x; norm_num [signed_eq,phase,weight]
    rcases hw x.val (fun e => h (Subtype.ext e)) with w|w|w <;> norm_num [h,signed_eq,phase,w]
  have expand (x : Fix) : (signedWeight x.val.val)^2 =
      ∑ i, ∑ j, sign (x.val.val i) * sign (x.val.val j) := by
    simp only [← mul_sum, ← sum_mul, signedWeight, sq]
  have lower : m * (48 + (motion p : ℤ)) ≤ ∑ x : Fix, (signedWeight x.val.val)^2 := by
    simp_rw [expand]
    rw [sum_comm]
    have eq : (48 : ℤ) + motion p = ∑ i : Position, (1 + moved i) := by
      simp [sum_add_distrib,ms,Position]
    rw [eq,mul_sum]
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    have b := sum_le_sum (s := univ) (fun j _ => term i j)
    simpa [← mul_sum,sum_add_distrib] using b
  have b := bias_fixed (p := p) hw
  simp only [row,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,m,mul_add] at lower
  rw [mul_sub]
  omega

theorem fixed_motion_lower [Fintype C] [Fintype Fix] (hw : AllowedWeights C) (hp : Preserves C p) :
    40 * ((Fintype.card C : ℤ) - Fintype.card Fix) ≤ (Fintype.card C : ℤ) * motion p := by
  let y (x : C) : C := x + ⟨_, hp x⟩
  have word (x : C) : signedWeight (y x).val ≤ 8 + (if x ∈ Fix then 40 else 0) := by
    rw [signed_eq]
    split
    · omega
    next h =>
      have ne : y x ≠ 0 := by
        intro e
        apply h
        intro i
        have t := congrFun (congrArg Subtype.val e) i
        change x.val i + x.val (p i) = 0 at t
        exact (by decide : ∀ a b : ZMod 2, a+b=0 → b=a) _ _ t
      have := hw _ ne
      omega
  have b := sum_le_sum (s := univ) (fun x _ => word x)
  have eq : ∑ x : C, (if x ∈ Fix then (40:ℤ) else 0) = (Fintype.card Fix : ℤ) * 40 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Fintype.card_subtype]
  rw [sum_add_distrib,eq,sum_const,card_univ,nsmul_eq_mul] at b
  unfold signedWeight at b
  rw [sum_comm] at b
  have term (i : Position) :
      (Fintype.card C : ℤ) * (1 - (if p i ≠ i then 1 else 0)) ≤ ∑ x : C, sign ((y x).val i) := by
    have t := orthogonal (ev C i + ev C (p i))
    change (∑ x : C, sign ((y x).val i)) =
      if ∀ x : C, x.val i + x.val (p i) = 0 then (Fintype.card C : ℤ) else 0 at t
    rw [t]
    by_cases h : p i = i
    · have zero : ∀ a : ZMod 2, a+a=0 := by decide
      simp [h,zero]
    simp only [ite_eq_left h,sub_self,mul_zero]
    split <;> simp
  have low := le_trans (sum_le_sum (s := univ) (fun i _ => term i)) b
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole,mul_sub] at low
  have c : Fintype.card Position = 48 := Fintype.card_fin _
  rw [c] at low
  unfold motion
  omega

/-- A nonidentity action on the words moves at least 35 coordinates.
No projectivity or full support is needed. -/
theorem large_motion (dim : Module.finrank (ZMod 2) C = 9)
    (hw : AllowedWeights C) (hp : Preserves C p) :
    Module.finrank (ZMod 2) Fix = 9 ∨ (Module.finrank (ZMod 2) Fix ≤ 6 ∧ 35 ≤ motion p) := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype Fix := Fintype.ofFinite Fix
  have lo := fixed_motion_lower hw hp
  have hi := fixed_motion_upper (p := p) hw
  have hc : Fintype.card C = 512 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),dim,ZMod.card]; decide
  have hk : Fintype.card Fix = 2 ^ Module.finrank (ZMod 2) Fix := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  rw [hc] at lo
  have d := (fixedSubcode C p).finrank_le
  by_cases h : Module.finrank (ZMod 2) Fix ≤ 6
  · have b : Fintype.card Fix ≤ 64 := by
      rw [hk]; exact Nat.pow_le_pow_right (by decide : 0 < 2) h
    exact .inr ⟨h,by omega⟩
  left
  by_contra n
  have alt : Fintype.card Fix = 128 ∨ Fintype.card Fix = 256 := by
    rw [hk]
    have : Module.finrank (ZMod 2) Fix = 7 ∨ Module.finrank (ZMod 2) Fix = 8 := by omega
    rcases this with t|t <;> rw [t] <;> decide
  rcases alt with t|t <;> rw [t] at lo hi <;> omega

end ThreeWeight
