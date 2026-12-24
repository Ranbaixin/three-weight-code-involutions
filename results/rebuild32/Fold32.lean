module

public import Fold32Recognition
public import Fold32Counts

/-! Two equivalent tests for the length-32 family, one using three
adjacent weight sums with the dimension and one using an energy with
the minimum-distance condition. -/
@[expose] public section
namespace ThreeWeight.General.Fold32
open Sharp32 Pin32
noncomputable section

variable (C : Space 32)

/-- No hypothesis on dimension, support or distance is needed. -/
theorem parity32_unconditional (h : energy C = 31744) : ∃ i, parityAt C i :=
  parity32 C (rank32 C h) h

theorem energy32_iff :
    energy C = 31744 ↔
      Module.finrank (ZMod 2) C = 10 ∧ ∃ i, parityAt C i ∧ SeparatedOff C i :=
  even_energy_iff C (by decide) 10

theorem family_iff_distance_energy :
    Mark32.Family C ↔ (∀ x : C, x ≠ 0 → 12 ≤ wt x.val) ∧ energy C = 31744 := by
  constructor
  · intro h
    exact ⟨h.1,(family_iff_energy C h.1 h.2.1).mp h⟩
  · rintro ⟨d,h⟩
    exact (family_iff_energy C d (rank32 C h)).mpr h

/-- With dimension and distance fixed, every gap test can be read
from the three weight sums, or from the second moment alone. -/
theorem recognition (d : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (k : Module.finrank (ZMod 2) C = 10) :
    ((∃ i, uncovered C i) ↔ Collapsed C) ∧
    (Collapsed C ↔ energy C = 31744) ∧
    (energy C = 31744 ↔ energy C < 33792) := by
  have gap : Mark32.Family C ↔ ∃ i, uncovered C i :=
    ⟨fun h => h.2.2, fun h => ⟨d,k,h⟩⟩
  have counts : Mark32.Family C ↔ Collapsed C :=
    (family_iff C).trans ⟨fun h => h.2,fun h => ⟨k,h⟩⟩
  have exactTest := family_iff_energy C d k
  exact ⟨gap.symm.trans counts, counts.symm.trans exactTest,
    exactTest.symm.trans (family_iff_lt C d k)⟩

end
end ThreeWeight.General.Fold32
