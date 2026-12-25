module
public import Min32SetRows

/-! Two rank certificates for representative 1. -/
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

def tableJ1R2 : ℕ := 0x7b122eb8d2782d78b2d47e181bbe7dd8eedd87b447b78474271bd7148e71d4d4a53cccaa0c56cf6a6cfa9c0ac5909fca30f365a699996666f9353506505f36c62b4d187e82271bbee28b48de4be14b1ebe82b17217e8b2b27744e1d2de2ee212f563fa6c5c09f9ac3ca5aacc95cfa90c60ac5360c9c650a0a96a03c000000000

theorem seedJ1R2 : Checked (parent true false) 2 tableJ1R2 where
  rank := by decide
  add := by decide +kernel
  inside := rows true false 41 823 993 930 804 tableJ1R2 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

def tableJ1R3 : ℕ := 0x27721b4e1e22d2ee3f036a560653a3f64747dede7e17177e5f36afc666666666b2bdb2428bed7be2aaccc35a939c0afad28877d2ebd8be72caf906caf3a9cf6ad4dbd424ed8b1d84ccaaa53cf5fa6c9cb4ee11b48dbed814ac9f60ac95cfa90c41147d287844b48859650c306035c5902121b8b8187171183950c9a000000000

theorem seedJ1R3 : Checked (parent true false) 3 tableJ1R3 where
  rank := by decide
  add := by decide +kernel
  inside := rows true false 229 584 208 993 994 tableJ1R3 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

end Seeds


end
end ThreeWeight.General.Min32
