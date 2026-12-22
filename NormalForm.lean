module

public import Layers
import all Moments
import Mathlib.Tactic.Ring

/-! An alternative short certificate for the Walsh filtering step. The
coverage of the eight inputs and the exclusion of a lift of the last one
are separate problems. This module proves the implication in between. -/
@[expose] public section
namespace ThreeWeight.Unrestricted
open Finset Bias
open scoped Classical

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def bits (n : ℕ) : V := fun i => if n.testBit i.val then 1 else 0

def number (x : V) : ℕ :=
  (x 0).val + 2*(x 1).val + 4*(x 2).val + 8*(x 3).val + 16*(x 4).val +
  32*(x 5).val + 64*(x 6).val + 128*(x 7).val + 256*(x 8).val

theorem bits_number : ∀ n : Fin 512, number (bits n.val) = n.val := by decide +kernel

private noncomputable def enumV : Fin 512 ≃ V :=
  Equiv.ofBijective (fun i => bits i.val) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_fin,card]⟩
    intro i j h
    apply Fin.ext
    exact (bits_number i).symm.trans ((congrArg number h).trans (bits_number j)))

/-- ANF masks, including 0 for a constant monomial. -/
def polynomials : Fin 8 → List ℕ :=
  ![[3,5,10,12,17,20,21,34,40,42,48,64,65,66,67,128,132,136,140,256,272,288,304],
    [0,33,37,74,288,290,400], [0,5,37,74,290,400], [0,37,74,144,290,400],
    [0,7,32,33,34,81,137,160,162,256,257,260,264,268,289], [0,13,26,193,273,292],
    [0,13,26,193,257,273,288,292], [0,4,5,13,26,36,193,260,273,292]]

def evaluate (n : ℕ) : List ℕ → ℤ
  | [] => 1
  | m :: ms => if n &&& m = m then -evaluate n ms else evaluate n ms

def representative (i : Fin 8) (x : V) := evaluate (number x) (polynomials i)
def model := representative 0

private def accumulate (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => accumulate f n + f n

private theorem accumulate_sum (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range n, f i = accumulate f n := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [sum_range_succ,ih,accumulate]

private def frequency (i : Fin 8) (j : Fin 9) :=
  accumulate (fun n => evaluate n (polynomials i) * bitSign (bits n j)) 512

private theorem compute (i : Fin 8) (j : Fin 9) :
    transform (representative i) (LinearMap.proj j) = frequency i j := by
  unfold transform frequency
  rw [← accumulate_sum,← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv enumV
  intro n
  change evaluate n.val _ * bitSign (bits n.val j) =
    evaluate (number (bits n.val)) _ * bitSign (bits n.val j)
  rw [bits_number]

def forbidden : Fin 8 → Fin 9 := ![0,5,1,1,0,0,0,0]

theorem model_transform (j : Fin 9) :
    transform model (LinearMap.proj j) = if j.val < 6 then 72 else 40 := by
  rw [model,compute]
  revert j
  decide +kernel

theorem obstruction (i : Fin 8) (ne : i ≠ 0) :
    transform (representative i) (LinearMap.proj (forbidden i)) = -104 := by
  rw [compute]
  revert i
  decide +kernel

end ThreeWeight.Unrestricted
