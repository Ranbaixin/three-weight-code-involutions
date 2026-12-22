module
public import FullCoverage

/-! An exact integer Walsh computation on a bit vector, indexed in binary order. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Twist Bias Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

def signAt (p i : ℕ) : ℤ := if p.testBit i then -1 else 1

def coeff (p t : ℕ) : ℕ → ℕ → ℤ
  | 0, a => signAt p a
  | n+1, a =>
    let f := coeff p t n a
    let g := coeff p t n (a+2^n)
    if t.testBit n then f-g else f+g

def mark8 (v : ℤ) : ℕ := if v=8 ∨ v= -8 then 1 else 0

def hits (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => hits p n + mark8 (coeff p n 9 0)

def readCube (n i : ℕ) : Cube n := fun j => if i.testBit (n-1-j.val) then 1 else 0

def address : (n : ℕ) → Cube n → ℕ
  | 0, _ => 0
  | n+1, x => (x 0).val * 2^n + address n (Fin.tail x)

end ThreeWeight.Unrestricted.Four
