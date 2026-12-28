module
public import Odd32Bits

/-! A transitive coordinate action reduces the odd part of the cube to a single translate. -/
@[expose] public section
namespace ThreeWeight.General.Odd32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def Close (D : Space 32) (y : W) := ∃ x : D, wt (x.val + y) ≤ 7

variable {D : Space 32} {H : W → Prop}

theorem close_shift {y : W} (hy : Close D y) {x : W} (hx : x ∈ D) : Close D (x + y) := by
  obtain ⟨z,hz⟩ := hy
  refine ⟨⟨z.val + x,D.add_mem z.property hx⟩,?_⟩
  change wt (z.val + x + (x + y)) ≤ 7
  rw [← add_assoc,add_assoc z.val, cancelFun,add_zero]
  exact hz

theorem close_pull {p : P} {C : Space 32} (hp : Carries C D p) (y : W)
    (hy : Close D (pull p y)) : Close C y := by
  obtain ⟨x,hx⟩ := hy
  let z := (pull p).symm x.val
  have e : pull p z = x.val := (pull p).apply_symm_apply _
  have hz : z ∈ C := (hp z).mpr (by change pull p z ∈ D; rw [e]; exact x.property)
  refine ⟨⟨z,hz⟩,?_⟩
  change wt (z + y) ≤ 7
  rwa [← pull_weight p,map_add,e]

theorem odd_pull {C : Space 32} (h : Equivalent C D) (hd : OddBound D) : OddBound C := by
  obtain ⟨p,hp⟩ := h
  intro y hy
  exact close_pull (p := p) hp y (hd _ (by rwa [pull_weight]))

def Stable (H : W → Prop) (p : P) := ∀ w, H w → H (pull p w)

theorem Stable.pow {p : P} (h : Stable H p) (n : ℕ) : Stable H (p ^ n) := by
  intro w hw
  induction n with
  | zero => exact hw
  | succ n ih => rw [pow_succ]; exact h _ ih

theorem zero_fixed (n : ℕ) : (R^n) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih]; rfl

theorem unit_sum (y : W) : ∑ i ∈ supp y, unit i = y := by
  funext j
  rw [Finset.sum_apply]
  simp only [unit_value]
  rcases Class32.bit (y j) with b | b <;> simp [supp,b]

theorem odd_sum (y : W) (hy : wt y % 2 = 1) :
    unit 0 + ∑ i ∈ supp y, (unit i + unit 0) = y := by
  have h : (supp y).card = 1 + 2 * (wt y / 2) := by
    change wt y = _
    omega
  rw [sum_add_distrib,unit_sum,sum_const,h,add_smul,one_smul,mul_comm 2,mul_smul,two_smul,
    cancelFun,smul_zero,add_zero,add_comm y,← add_assoc,cancelFun,zero_add]

/-- One tetrad test per coordinate is enough. Rotation supplies the remaining
directions, and translation by one moves the normalized exceptional point. -/
theorem odd_of_frame {t : P} (h0 : H 0)
    (ha : ∀ x y, H x → H y → H (x+y)) (hr : Stable H R) (ht : Stable H t)
    (et : t 0 = 1) (ir : R ∈ isometries D) (it : t ∈ isometries D)
    (tetra : ∀ j : I, ∃ k : I, H (unit j + (unit 1 + unit 0) + unit k))
    (small : ∀ x, H x → Close D (unit 0 + x)) : OddBound D := by
  let K := fun y : W => ∃ j : I, H (y + unit j)
  have kp {p : P} (hp : Stable H p) (y : W) (hy : K y) : K (pull p y) := by
    obtain ⟨j,hj⟩ := hy
    have e : pull p (unit j) = unit (p.symm j) := by
      simpa only [p.apply_symm_apply] using unit_pull p (p.symm j)
    refine ⟨p.symm j,?_⟩
    simpa only [map_add,e] using hp _ hj
  have shift1 (y : W) (hy : K y) : K (y + (unit 1 + unit 0)) := by
    obtain ⟨j,hj⟩ := hy
    obtain ⟨k,hk⟩ := tetra j
    refine ⟨k,?_⟩
    have h := ha _ _ hj hk
    rwa [← add_assoc,← add_assoc,add_assoc y (unit j),cancelFun,add_zero] at h
  have shift (y : W) (hy : K y) (j : I) : K (y + (unit j + unit 0)) := by
    by_cases h : j = 0
    · rwa [h,cancelFun,add_zero]
    obtain ⟨n,rfl⟩ := reaches j h
    let p := R^n
    have hn : Stable H p⁻¹ := by
      have hpow : p ^ 31 = 1 := by
        rw [show p = R ^ n from rfl,← pow_mul,mul_comm,pow_mul,period,one_pow]
      have pinv : p⁻¹ = p ^ 30 := inv_eq_of_mul_eq_one_right (by rwa [← pow_succ'] )
      rw [pinv]
      exact (hr.pow n).pow 30
    have r := kp hn _ (shift1 _ (kp (hr.pow n) y hy))
    have z : pull p⁻¹ (unit 0) = unit 0 := by
      have d : p⁻¹ 0 = 0 := p.symm_apply_eq.mpr (zero_fixed n).symm
      simpa only [d] using unit_pull p⁻¹ 0
    have o : pull p⁻¹ (unit 1) = unit (p 1) := by
      have z1 : p⁻¹ (p 1) = 1 := p.symm_apply_apply 1
      simpa only [z1] using unit_pull p⁻¹ (p 1)
    have e : pull p⁻¹ (pull p y) = y := by
      funext i
      exact congrArg y (p.apply_symm_apply i)
    change K (y + (unit (p 1) + unit 0))
    change K (pull p⁻¹ (pull p y + (unit 1 + unit 0))) at r
    simpa only [map_add,z,o,e] using r
  intro y hy
  have cover (s : Finset I) : K (unit 0 + ∑ i ∈ s, (unit i + unit 0)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty,add_zero]
      exact ⟨0,by rwa [cancelFun]⟩
    | @insert i s h ih =>
      rw [sum_insert h,add_comm (unit i + unit 0),← add_assoc]
      exact shift _ ih i
  have ky := cover (supp y)
  rw [odd_sum y hy] at ky
  obtain ⟨j,hj⟩ := ky
  have one (z : W) (hz : H (z + unit 0)) : Close D z := by
    have hh := small _ hz
    rw [add_comm z (unit 0),← add_assoc,cancelFun,zero_add] at hh
    exact hh
  by_cases e : j = 0
  · exact one y (e ▸ hj)
  obtain ⟨k,rfl⟩ := reaches j e
  apply close_pull (p := R^k) ((isometries D).pow_mem ir k) y
  apply close_pull (p := t) it
  apply one
  have r := hr.pow k _ hj
  rw [map_add,unit_pull] at r
  have u : pull t (unit 1) = unit 0 := by simpa only [et] using unit_pull t 0
  simpa only [map_add,u] using ht _ r

end
end ThreeWeight.General.Odd32
