module
public import CodeSpec

/- Isolated challenge. The solution does not depend on this file. -/
@[expose] public section
namespace ThreeWeight

theorem maximum_self_complementary_arbitrary :
    IsGreatest {k : ℕ | ∃ C : Code, (1 : Word) ∈ C ∧
      (∀ x ∈ C, x ≠ 0 → 20 ≤ weight x ∧ 4 ∣ weight x) ∧
      Module.finrank (ZMod 2) C = k} 9 := by sorry

end ThreeWeight
