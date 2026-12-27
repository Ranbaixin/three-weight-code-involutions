module
public import Vocabulary
@[expose] public section
open ThreeWeight Scope
open scoped Classical
namespace Tests48

theorem oneLabel (C : Code) (a : C →+ ZMod 2) (d : Module.finrank (ZMod 2) C = 8)
    (h : AllowedWeights C) (ha : a ≠ 0) :
    pairs C 0 - 8 ≤ pairs C a ∧ pairs C a + pairs C 0 ≤ 16 := by sorry

theorem fourLabels (C : Code) (a b : C →+ ZMod 2) (d : Module.finrank (ZMod 2) C = 8)
    (h : AllowedWeights C) (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    pairs C 0 + pairs C a + pairs C b + pairs C (a + b) ≤ 25 := by sorry

theorem punctureTable :
    (∀ z ≤ 3, IsGreatest {p : ℤ | admissible z p} 12) ∧
    IsGreatest {p : ℤ | admissible 4 p} 9 ∧ ¬ ∃ p : ℤ, admissible 5 p := by sorry

end Tests48
