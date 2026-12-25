module
public import Min32SetRows

/-! Two rank certificates for representative 2. -/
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

namespace Seeds

def tableJ2R1 : ℕ := 0xdd87441e1d84de477be2b821bbe122784b2de1878b2e7bdeed481db82d4b87e103fc956ac3ff0f33a5996955659af30c955630f35555aaaa3333ccccf33056952eb7128beeb488d288d2eeb448d174edb81db712781e2d4b1e784b2dde7bd174f0ccc3ff30cf59a656a93fc096aaa59966666666a665fc3fc0039a5900000000

theorem seedJ2R1 : Checked (parent false true) 1 tableJ2R1 where
  rank := by decide
  add := by decide +kernel
  inside := rows false true 994 993 292 648 1008 tableJ2R1 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

def tableJ2R2 : ℕ := 0x1ed288bbded112e2f6ca09ca36c99393b8b7748478b4eedd50aff5f590ac6fac717e1817b17d824e996699665965033fd71be42817187e713f036559ff00ff00e1d277bb21d1ede209caf6cac9c96c9347b78b8487b411ddafaf0af56fac90ac8e7ee7174e7d7d4e66666666a665fc3f281b1b28e8188171c0039a5900000000

theorem seedJ2R2 : Checked (parent false true) 2 tableJ2R2 where
  rank := by decide
  add := by decide +kernel
  inside := rows false true 994 560 993 964 8 tableJ2R2 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

end Seeds


end
end ThreeWeight.General.Min32
