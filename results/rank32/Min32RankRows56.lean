module
public import Min32RankRows

/-! Checked subcode of the shifted exponent-5 model in dimension 6. -/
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

namespace Test.Rows56

def w : ℕ := 0x42db24429a9a0c0c22d28788fa93afc60c59a60cd4188e426c5005c6b4112d88f6ca09ca2e8b218496c3aa004e82824eb8488b846009a3cad841284e0000000042db24429a9a0c0c22d28788fa93afc60c59a60cd4188e426c5005c6b4112d88f6ca09ca2e8b218496c3aa004e82824eb8488b846009a3cad841284e00000000
def u : ℕ := 0x90f9533a
def v : ℕ := 0xc355cca5
def coeff := code 323 837 457 80 0 833 416

private theorem mem (a : Slot) : digits (mask v u w a) ∈ model true := by
  have e : ∀ z : Slot, mask v u w z = word true (coeff z) := by decide +kernel
  rw [e]
  exact word_mem _ _

theorem checked : Checked (model true) false v u w where
  add := by decide +kernel
  inside := mem
  zero := by decide +kernel
  low := by decide +kernel

end Test.Rows56

end
end ThreeWeight.General.Min32
