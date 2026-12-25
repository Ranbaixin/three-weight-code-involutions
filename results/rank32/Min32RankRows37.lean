module
public import Min32RankRows

/-! Checked subcode of the shifted exponent-3 model in dimension 7. -/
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

namespace Test.Rows37

def w : ℕ := 0xc6c95faf82418db1e4284e7da0a09c63c6c6fa05824e281be427ebd7a0af39c9e2e27b7ba66aa965c0036aa9848bb8b7e2edded1a6650ccfc00ccf0384841d1d424d42b206c590ac60ac53602424817e4242e71806ca350660a3f6ca242b24d46666666622eeb478448777b4000fa5aa6669c3cc22e111d24488d21e00000000
def u : ℕ := 0x60ca3a90
def v : ℕ := 0xdbd424d4
def coeff := code 897 645 263 408 680 200 392

private theorem mem (a : Slot) : digits (mask v u w a) ∈ model false := by
  have e : ∀ z : Slot, mask v u w z = word false (coeff z) := by decide +kernel
  rw [e]
  exact word_mem _ _

theorem checked : Checked (model false) true v u w where
  add := by decide +kernel
  inside := mem
  zero := by decide +kernel
  low := by decide +kernel

end Test.Rows37

end
end ThreeWeight.General.Min32
