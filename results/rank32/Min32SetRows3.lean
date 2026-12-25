module
public import Min32SetRows

/-! Two rank certificates for representative 3. -/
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

def tableJ3R2 : ℕ := 0xdd87441e841d47de9c5f0a36c5c509f6e27b21b8bbe12278a3a36f90fa396c509350fac6cacaf906d288b4ee8b12b72eacac9f60f5369ca0ed74d148b4eed2886969969630f3955628b1d8be712bdb7e5695f3300f0ff0f0174dbd184ed7bed827be284e7e242b8e666666663ffc65a618424de841d84e28599a03c000000000

theorem seedJ3R2 : Checked (parent true true) 2 tableJ3R2 where
  rank := by decide
  add := by decide +kernel
  inside := rows true true 993 336 994 324 72 tableJ3R2 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

def tableJ3R3 : ℕ := 0x5695f3300f0ff0f09c36fa50c5acf990cc99f05a9503f39a063af93a5fa0fafa6969969630f39556a3ca9ff6fa509c36f36595fcaaff963c39c69c9c605c9f5c36c96c6c6f536facfc6a650ca5f066ccacc56f06f55f6cc6666666663ffc65a6093509ca50af0a0ac39600aa9a0c036a93390aa0caa30960599a03c000000000

theorem seedJ3R3 : Checked (parent true true) 3 tableJ3R3 where
  rank := by decide
  add := by decide +kernel
  inside := rows true true 993 836 890 994 968 tableJ3R3 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

end Seeds


end
end ThreeWeight.General.Min32
