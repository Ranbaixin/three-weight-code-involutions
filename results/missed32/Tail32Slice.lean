module
public import Tail32Spec

/-! A constant slice of the weight-twenty words determines a linear form. -/
@[expose] public section
namespace ThreeWeight.General.Bisect32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {D : Space 32} {i : Fin 32}

private theorem single_pair_at (hz : ∀ x : D, x.val i = 0)
    {f : Form D} (hf : f ≠ 0) (s : Single f) : Double f := by
  obtain ⟨j,rfl⟩ := s
  have z : coordinate D i = 0 := LinearMap.ext hz
  have ne : j ≠ i := by rintro rfl; exact hf z
  rcases lt_or_gt_of_ne ne with a|a
  · exact ⟨j,i,a,by rw [z,add_zero]⟩
  · exact ⟨i,j,a,by rw [z,zero_add]⟩

theorem bias_nonzero_twenty (h : Allowed D) (k : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val i = 0) (f : Form D) (hf : f ≠ 0) :
    -54 ≤ bias f 20 ∧ bias f 20 ≤ 10 := by
  obtain ⟨_,q,r⟩ := slices h k f hf
  by_cases t : Single f
  · rw [ite_eq_left t] at q
    rw [ite_eq_left (single_pair_at hz hf t)] at r
    omega
  rw [ite_eq_right t] at q
  split at r <;> omega

theorem bias_zero_twenty (h : Allowed D) (k : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val i = 0) : bias (0 : Form D) 20 = 186 := by
  let : Fintype D := Fintype.ofFinite _
  have pos := (zeros_pos_iff D).mpr ⟨i,hz⟩
  obtain ⟨_,_,_,a⟩ := (spectrum D h k).resolve_left (fun g => pos.ne' g.1)
  have sum := bin_sum D 20
  rw [a] at sum
  simpa [bias,bin] using sum

theorem bias_slice_identity (f g : Form D) (b : B)
    (c : ∀ x : D, wt x.val = 20 → g x = 0 → f x = b) :
    bias f 20 + bias (f + g) 20 =
      (if b = 0 then (1:ℤ) else -1) * (bias (0 : Form D) 20 + bias g 20) := by
  let : Fintype D := Fintype.ofFinite _
  unfold bias
  simp only [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hw : wt x.val = 20
  · simp only [ite_eq_left hw,LinearMap.add_apply,LinearMap.zero_apply,ite_true]
    have check : ∀ r s t : B, (s = 0 → r = t) →
        (if r = 0 then (1:ℤ) else -1) + (if r+s = 0 then 1 else -1) =
        (if t = 0 then (1:ℤ) else -1) * (1 + (if s = 0 then 1 else -1)) := by
      decide +kernel
    exact check _ _ _ (c x hw)
  · simp [hw]

/-- In a three-weight space with a zero coordinate, a nonzero form constant
on the weight-twenty words killed by g must coincide with g there and globally. -/
theorem slice_constant (h : Allowed D) (k : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val i = 0) (f g : Form D) (hf : f ≠ 0) (b : B)
    (c : ∀ x : D, wt x.val = 20 → g x = 0 → f x = b) :
    f = g ∧ b = 0 := by
  have q := bias_slice_identity f g b c
  have a := bias_nonzero_twenty h k hz f hf
  have z := bias_zero_twenty h k hz
  have lo (u : Form D) : -54 ≤ bias u 20 := by
    by_cases p : u = 0
    · rw [p,z]
      decide
    exact (bias_nonzero_twenty h k hz u p).1
  have g0 := lo g
  have t : b = 0 := by
    by_contra ne
    rw [ite_eq_right ne,neg_one_mul] at q
    have := lo (f+g)
    omega
  rw [ite_eq_left t,one_mul] at q
  have eq : f+g = 0 := by
    by_contra ne
    have := bias_nonzero_twenty h k hz (f+g) ne
    omega
  exact ⟨(bit_eq f g).mp (fun x => DFunLike.congr_fun eq x),t⟩

end
end ThreeWeight.General.Bisect32
