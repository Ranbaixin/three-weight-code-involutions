module
public import LowDualWindow
import all Universal
import all Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Column multiplicities and the strictly increasing part of a translation. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n : ℕ} (C : Space n)

def mult (a : Form C) : ℤ := ((univ.filter fun i => coord C i = a).card : ℤ)

def diff (f a : Form C) : ℤ := mult C (a+f) - mult C a

def RisingClosed (f : Form C) : Prop :=
  ∀ a b, 0 < diff C f a → 0 < diff C f b → 0 < diff C f (a+b)

def Bounded (f : Form C) : Prop := ∀ a, diff C f a ≤ 1

end
end ThreeWeight.General.LowDual
