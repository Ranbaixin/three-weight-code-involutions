module
public import Min32SetRows

/-! Two rank certificates for representative 0. -/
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

def tableJ0R1 : ℕ := 0x271b28eb2b4d187e4d2b7e18417d4e8d88bbe1d284edd147e28bb721eedd87b41bbe822717e8b2b2718ed4d47dd8e441b41e4b1eb8487b8bde2e1dedd2782d78f5630593f93535069f535360930563f55ac3ccaa5695fc3f30f39a593ca5aaccc9c6af5fc5909fcaa3f6f9acafa0c939666666666a3056f30c56309500000000

theorem seedJ0R1 : Checked (parent false false) 1 tableJ0R1 where
  rank := by decide
  add := by decide +kernel
  inside := rows false false 994 993 804 968 80 tableJ0R1 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

def tableJ0R2 : ℕ := 0x966969969a3f590388bbe1d284edd147fc593f65f00f0ff0e28bb721eedd87b46305c9af6f53f93a7dd741eb7181717e09359f5c0563afc917e717181bb1278d8dd84e1b818e7e8e930ac65f9f5cf6cae7e818e8ebbe287df93a90acf56ca03978b4ee2274e2deb7666666666a3056f31284b8d11ed288440c56309500000000

theorem seedJ0R2 : Checked (parent false false) 2 tableJ0R2 where
  rank := by decide
  add := by decide +kernel
  inside := rows false false 994 900 993 488 624 tableJ0R2 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

end Seeds


end
end ThreeWeight.General.Min32
