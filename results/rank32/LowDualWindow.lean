module
public import LowDualDefs
import all Universal
import all Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The unpaired columns after translation. General binary spaces of length n. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n : ℕ} (C : Space n)

def Has (a : Form C) : Prop := ∃ i, coord C i = a

def Window (f a : Form C) : Prop := ¬ Has C a ∧ Has C (a + f)

def Closed (f : Form C) : Prop :=
  ∀ a b, Window C f a → Window C f b → Window C f (a + b)

def Projective : Prop := Function.Injective (coord C) ∧ ¬ Has C 0

def Kills (f : Form C) : Prop := ∀ x ∈ low C, f x = 0

end
end ThreeWeight.General.LowDual
