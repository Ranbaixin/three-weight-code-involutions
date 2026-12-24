module

public import Fold32Moment
import Mathlib.Tactic.Ring

/-! At even length the unnormalised energy determines the dimension. -/
@[expose] public section
namespace ThreeWeight.General.Fold32
noncomputable section

private theorem not_higher {a b : ℤ} {k l : ℕ} (ha : a % 2 = 1)
    (h : a * 2 ^ k = b * 2 ^ l) : ¬k < l := by
  intro lt
  obtain ⟨s,hs⟩ : ∃ s, l = k + s + 1 := ⟨l - (k+1), by omega⟩
  have eq : a * 2 ^ k = (2 * (b * 2 ^ s)) * 2 ^ k := by
    rw [h,hs,pow_succ,pow_add]
    ring
  have cancel := mul_right_cancel₀ (pow_ne_zero k (by decide : (2 : ℤ) ≠ 0)) eq
  omega

theorem rank_of_energy {n k : ℕ} (C : Space n) (hn : n % 2 = 0)
    {a : ℤ} (ha : a % 2 = 1) (h : energy C = a * 2 ^ k) :
    Module.finrank (ZMod 2) C = k := by
  rw [energy_eq] at h
  have odd : ((n : ℤ) + 1 + 2 * ((pairs C : ℤ) - parityCount C)) % 2 = 1 := by omega
  have lower := not_higher odd h
  have upper := not_higher ha h.symm
  omega

theorem rank32 (C : Space 32) (h : energy C = 31744) :
    Module.finrank (ZMod 2) C = 10 :=
  rank_of_energy C (by decide) (a := 31) (by decide) (by rw [h]; decide)

end
end ThreeWeight.General.Fold32
