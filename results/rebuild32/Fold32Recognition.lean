module

public import Fold32Rank
public import Fold32Boundary

/-! For even lengths a single unnormalised energy identifies the
dimension and a puncturing to an even code with distinct columns. -/

@[expose] public section
namespace ThreeWeight.General.Fold32
noncomputable section

variable {n : ℕ}

theorem even_energy_iff (C : Space n) (hn : n % 2 = 0) (k : ℕ) :
    energy C = ((n : ℤ) - 1) * 2 ^ k ↔
      Module.finrank (ZMod 2) C = k ∧ ∃ i, IsParity C i ∧ SeparatedOff C i := by
  constructor
  · intro h
    have odd : ((n : ℤ) - 1) % 2 = 1 := by omega
    have dim := rank_of_energy C hn odd h
    exact ⟨dim,(energy_min_iff C).mp (by rw [dim]; exact h)⟩
  · rintro ⟨dim,h⟩
    rw [← dim]
    exact (energy_min_iff C).mpr h

private theorem coeff_eq (a b c d : ℕ) (h : a + d = b + c) :
    (n : ℤ) + 1 + 2 * ((a : ℤ) - c) = (n : ℤ) + 1 + 2 * ((b : ℤ) - d) := by omega

theorem equal_energy_iff (C D : Space n) (hn : n % 2 = 0) :
    energy C = energy D ↔
      Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) D ∧
      pairs C + parityCount D = pairs D + parityCount C := by
  constructor
  · intro h
    rw [energy_eq D] at h
    have dim := rank_of_energy C hn (by omega) h
    rw [energy_eq C,dim] at h
    have eq := mul_right_cancel₀
      (pow_ne_zero (Module.finrank (ZMod 2) D) (by decide : (2 : ℤ) ≠ 0)) h
    exact ⟨dim,by omega⟩
  · rintro ⟨dim,eq⟩
    rw [energy_eq C,energy_eq D,dim,coeff_eq (n := n) _ _ _ _ eq]

end
end ThreeWeight.General.Fold32
