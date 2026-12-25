module
public import Min32RankRows

/-! Checked subcode of the shifted exponent-5 model in dimension 7. -/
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

namespace Test.Rows57

def w : ℕ := 0x818ee8e799f069ff84b77bb79cc9faaf0096f09918e8718105af63c91dd1e2d1841db8219c63393981242b71995aaa690505a05f1d7b2147003c330f1842b21799cc5af081b2dbe89cf5c9a0848b48b818d4428e00aac3961dedd1de059350c69c5f0a3684218b2e996699668118187e1d47124805399350187e811800000000
def u : ℕ := 0x8887d222
def v : ℕ := 0x7e18e77e
def coeff := code 898 260 905 401 673 195 897

private theorem mem (a : Slot) : digits (mask v u w a) ∈ model true := by
  have e : ∀ z : Slot, mask v u w z = word true (coeff z) := by decide +kernel
  rw [e]
  exact word_mem _ _

theorem checked : Checked (model true) true v u w where
  add := by decide +kernel
  inside := mem
  zero := by decide +kernel
  low := by decide +kernel

end Test.Rows57

end
end ThreeWeight.General.Min32
