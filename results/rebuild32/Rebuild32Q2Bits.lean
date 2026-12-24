module
public import Hit32Words

/-! Count four coordinate positions lying in exactly two minimum supports.
Masks use the two five-bit coefficient blocks of Hit32. -/
@[expose] public section
namespace ThreeWeight.General.Rebuild32.Q2
open Odd32 (I idx)
noncomputable section

/-- Remove the least significant one twice. -/
def two (x : ℕ) : Bool :=
  let y := x &&& (x - 1)
  (y != 0) && ((y &&& (y - 1)) == 0)

/-- Exclude or include the last position, keeping the current intersection. -/
def tally (m : I → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, a => if k = 0 ∧ two a = true then 1 else 0
  | _ + 1, 0, a => if two a = true then 1 else 0
  | n + 1, k + 1, a => tally m n (k + 1) a + tally m n k (a &&& m (idx n))

abbrev bitSpec (m : I → ℕ) (l q : ℕ) :=
  ∀ a b i : I, (m i).testBit (Hit32.cell a b) =
    (decide (Odd32.pop (Hit32.bits l q a b) = 12) && (Hit32.bits l q a b).testBit i.val)

end
end ThreeWeight.General.Rebuild32.Q2
