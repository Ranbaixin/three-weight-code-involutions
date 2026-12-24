module
public import Puncture32Residual
public import Puncture32Parity

/-! The residual of a word of weight 13 or 14 would give, after parity
extension, an even [19,10] code of distance at least 6. From weight 17
or 18 we can force one of those two weights. A weight-19 word is
impossible by counting cosets alone. -/
@[expose] public section
namespace ThreeWeight.General.Parent32
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Puncturing the last coordinate lowers distance by at most one.
Re-extending by overall parity gives an even code of the same dimension. -/
theorem forbid_any_19
    (h19 : ∀ C : Space 19, (∀ y : C, 2 ∣ wt y.val) →
      (∀ y : C, y ≠ 0 → 6 ≤ wt y.val) → Module.finrank (ZMod 2) C = 10 → False)
    (R : Space 19) (hr : ∀ y : R, y ≠ 0 → 6 ≤ wt y.val)
    (hR : Module.finrank (ZMod 2) R = 10) : False := by
  have dist (y : R) (hy : y ≠ 0) : 5 ≤ wt (fun i : Fin 18 => y.val i.castSucc) := by
    have lo := hr y hy
    have cut : wt y.val = wt (fun i : Fin 18 => y.val i.castSucc) +
        (if y.val (Fin.last 18) ≠ 0 then 1 else 0) := by
      simp only [wt,card_filter]
      exact Fin.sum_univ_castSucc _
    split_ifs at cut <;> omega
  obtain ⟨C,hc,hm,hk'⟩ := parity19 R Fin.castSucc dist hR
  exact h19 C hc hm hk'

/-- Appending overall parity also rules out the length-18 predecessor. -/
theorem forbid_any_18
    (h19 : ∀ C : Space 19, (∀ y : C, 2 ∣ wt y.val) →
      (∀ y : C, y ≠ 0 → 6 ≤ wt y.val) → Module.finrank (ZMod 2) C = 10 → False)
    (R : Space 18) (hr : ∀ y : R, y ≠ 0 → 5 ≤ wt y.val)
    (hR : Module.finrank (ZMod 2) R = 10) : False := by
  obtain ⟨C,hc,hm,hk'⟩ := parity19 R id hr hR
  exact h19 C hc hm hk'

/-- The short even-code obstruction is used precisely in these two cases. -/
theorem small_excluded_of_19
    (h19 : ∀ C : Space 19, (∀ y : C, 2 ∣ wt y.val) →
      (∀ y : C, y ≠ 0 → 6 ≤ wt y.val) → Module.finrank (ZMod 2) C = 10 → False)
    (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (x : D) :
    wt x.val ≠ 13 ∧ wt x.val ≠ 14 := by
  constructor
  · intro hw
    obtain ⟨R,hR,hr,_⟩ := puncture_residual (m := 19) (k := 10)
      D hd hk x (by omega) (by omega) (by omega)
    rw [hw] at hr
    exact forbid_any_19 h19 R hr hR
  · intro hw
    obtain ⟨R,hR,hr,_⟩ := puncture_residual (m := 18) (k := 10)
      D hd hk x (by omega) (by omega) (by omega)
    rw [hw] at hr
    exact forbid_any_18 h19 R hr hR

/-- The residual would be a binary [13,10] code of distance at least 3. -/
theorem no_nineteen (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (x : D) :
    wt x.val ≠ 19 := by
  intro hw
  obtain ⟨R,hR,hr,_⟩ := puncture_residual (m := 13) (k := 10)
    D hd hk x (by omega) (by omega) (by omega)
  obtain ⟨z,hz,_,hwz⟩ := even_collision (k := 1) R (by rw [hR];decide)
  have low := hr z hz
  omega

/-- A weight-17 or weight-18 word yields a weight-four word on the
residual. Its two lifts have total weight 25 or 26. -/
theorem excluded_of_19
    (h19 : ∀ C : Space 19, (∀ y : C, 2 ∣ wt y.val) →
      (∀ y : C, y ≠ 0 → 6 ≤ wt y.val) → Module.finrank (ZMod 2) C = 10 → False)
    (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (x : D) :
    wt x.val ≠ 17 ∧ wt x.val ≠ 18 ∧ wt x.val ≠ 19 := by
  have allowed (y : D) (hy : y ≠ 0) : wt y.val = 12 ∨ 15 ≤ wt y.val := by
    have nh := small_excluded_of_19 h19 D hd hk y
    have low := hd y hy
    omega
  have both (hw : wt x.val = 17 ∨ wt x.val = 18) : False := by
    let m := 32 - wt x.val
    have hm : wt x.val + m = 32 := by dsimp [m];omega
    obtain ⟨R,hR,hr,lift⟩ := puncture_residual (m := m) (k := 10)
      D hd hk x (by omega) (by omega) hm
    have room : 2 ^ (m - Module.finrank (ZMod 2) R) < m.choose 2 := by
      rw [hR]
      rcases (show m = 14 ∨ m = 15 by omega) with h|h <;> rw [h] <;> decide
    obtain ⟨z,hz,he,hc⟩ := even_collision R room
    obtain ⟨y,hy,ha,total⟩ := lift z hz
    have low := hr z hz
    have a := allowed y hy
    have b := allowed (y+x) ha
    omega
  exact ⟨fun h => both (.inl h),fun h => both (.inr h),no_nineteen D hd hk x⟩

end
end ThreeWeight.General.Parent32
