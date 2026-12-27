module
public import Clique32Defs

/-! A finite test for the twelve listed ordered tuples.
The first row is already in the prescribed representative list.
Only the remaining four rows are required to be in increasing order. -/

@[expose] public section
namespace ThreeWeight.General.Clique32

def RowConstraints (a b c d e : ℕ) : Prop :=
  a ∈ reps ∧
  b < c ∧ c < d ∧ d < e ∧
  a ^^^ b ^^^ c ^^^ d ^^^ e = 1023 ∧
  Valid a ∧ Valid b ∧ Valid c ∧ Valid d ∧ Valid e ∧
  Valid (a ^^^ b) ∧ Valid (a ^^^ c) ∧
  Valid (a ^^^ d) ∧ Valid (a ^^^ e) ∧
  Valid (b ^^^ c) ∧ Valid (b ^^^ d) ∧ Valid (b ^^^ e) ∧
  Valid (c ^^^ d) ∧ Valid (c ^^^ e) ∧
  Valid (d ^^^ e)

theorem constraints_iff {a b c d e : ℕ} :
    RowConstraints a b c d e ↔ (a, b, c, d, e) ∈ solutions := by sorry

theorem twelve_distinct :
    solutions.length = 12 ∧ solutions.Nodup := by sorry

end ThreeWeight.General.Clique32
