module
public import Mark32Character

/-! Read the six coefficients of a lifted code from the three signed
slices, including both incidences for a repeated mark. -/
@[expose] public section
namespace ThreeWeight.General.Bisect32
open Finset Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {D : Space 32}

def bin (t : ℕ) (w : W) : ℤ := if wt w = t then 1 else 0

theorem bin_sum (C : Space 32) [Fintype C] (t : ℕ) :
    ∑ x : C, bin t x.val = (countAt C t : ℤ) := by
  rename_i inst
  rw [show inst = Fintype.ofFinite C from Subsingleton.elim _ _]
  simp [bin,countAt]

theorem bin_attach [Fintype D] (hz : ∀ x : D, x.val 0 = 0) (f : Form D) (t : ℕ) :
    ∑ x : D, bin t (attach D f x) = (countAt (extended D f) t : ℤ) := by
  let : Fintype (extended D f) := Fintype.ofFinite _
  let u : D ≃ₗ[B] extended D f := LinearEquiv.ofInjective _ (attach_injective D hz f)
  exact (Equiv.sum_comp u.toEquiv (fun y => bin t y.val)).trans (bin_sum _ t)

theorem read_slice (h : Allowed D) (hz : ∀ x : D, x.val 0 = 0) (f : Form D)
    (t : ℕ) (even : t % 2 = 0) :
    (countAt (extended D f) t : ℤ) + countAt (extended D f) (t+1) = countAt D t ∧
    (countAt (extended D f) t : ℤ) - countAt (extended D f) (t+1) = bias f t := by
  let : Fintype D := Fintype.ofFinite D
  have par (x : D) : wt x.val % 2 = 0 := parity_of_allowed h _ x.property
  have split (x : D) :
      bin t (attach D f x) + bin (t+1) (attach D f x) = bin t x.val ∧
      bin t (attach D f x) - bin (t+1) (attach D f x) =
        if wt x.val = t then (if f x = 0 then 1 else -1) else 0 := by
    have p := par x
    simp only [bin,wt_attach D hz]
    by_cases a : f x = 0 <;> simp only [a,ite_false,ite_true] <;>
      split_ifs <;> omega
  have a := sum_congr (s₁:=univ) rfl (fun x _ => (split x).1)
  have b := sum_congr (s₁:=univ) rfl (fun x _ => (split x).2)
  rw [sum_add_distrib,bin_attach hz,bin_attach hz,bin_sum] at a
  rw [sum_sub_distrib,bin_attach hz,bin_attach hz] at b
  exact ⟨a,b⟩

def Counts (C : Space 32) (a b c d e f : ℕ) : Prop :=
  countAt C 12 = a ∧ countAt C 13 = b ∧ countAt C 16 = c ∧
  countAt C 17 = d ∧ countAt C 20 = e ∧ countAt C 21 = f

theorem coefficients (h : Allowed D) (k : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val 0 = 0) (f : Form D) (hf : f ≠ 0) :
    (Single f ∧ Counts (extended D f) 190 120 255 272 66 120) ∨
    (¬Single f ∧ Double f ∧ Counts (extended D f) 158 152 255 272 98 88) ∨
    (¬Single f ∧ ¬Double f ∧ Counts (extended D f) 150 160 271 256 90 96) := by
  have pos := (zeros_pos_iff D).mpr ⟨0,hz⟩
  obtain ⟨_,a,b,c⟩ := (spectrum D h k).resolve_left (fun g => pos.ne' g.1)
  obtain ⟨p,q,r⟩ := slices h k f hf
  have u := read_slice h hz f 12 rfl
  have v := read_slice h hz f 16 rfl
  have w := read_slice h hz f 20 rfl
  rw [a] at u
  rw [b] at v
  rw [c] at w
  norm_num at u v w
  by_cases t : Single f
  · rw [ite_eq_left t] at q
    rw [ite_eq_left (double_of_single hz hf t)] at r
    exact .inl ⟨t,by unfold Counts; omega⟩
  rw [ite_eq_right t] at q
  right
  by_cases s : Double f
  · rw [ite_eq_left s] at r
    exact .inl ⟨t,s,by unfold Counts; omega⟩
  rw [ite_eq_right s] at r
  exact .inr ⟨t,s,by unfold Counts; omega⟩

end
end ThreeWeight.General.Bisect32
