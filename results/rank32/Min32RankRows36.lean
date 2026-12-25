module
public import Min32RankRows

/-! Checked subcode of the shifted exponent-3 model in dimension 6. -/
@[expose] public section
namespace ThreeWeight.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

set_option exponentiation.threshold 1024

namespace Test.Rows36

def w : ℕ := 0x474721210a93a039cf950ca982418db1c0036aa98dd7ebb148d147210505c6394242e7180f966600ca90ca9087444b88c506ac9088d22d884dd4811800000000474721210a93a039cf950ca982418db1c0036aa98dd7ebb148d147210505c6394242e7180f966600ca90ca9087444b88c506ac9088d22d884dd4811800000000
def u : ℕ := 0x690fff66
def v : ℕ := 0xb4778744
def coeff := code 838 330 656 546 0 961 642

private theorem mem (a : Slot) : digits (mask v u w a) ∈ model false := by
  have e : ∀ z : Slot, mask v u w z = word false (coeff z) := by decide +kernel
  rw [e]
  exact word_mem _ _

theorem checked : Checked (model false) false v u w where
  add := by decide +kernel
  inside := mem
  zero := by decide +kernel
  low := by decide +kernel

end Test.Rows36

end
end ThreeWeight.General.Min32
