module
public import SmallDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
namespace Low
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {G : Type} [AddCommGroup G]
variable (e : ∀ x : G, x+x=0)
include e

theorem exclude [Fintype G] (size : Fintype.card G = 256)
    (f : G → Bool) (q : cube f)
    (w : wt univ f = 36 ∨ wt univ f = 44 ∨ wt univ f = 52 ∨ wt univ f = 60) : False := by
  obtain ⟨u,j⟩ := smallD e size f q w
  obtain ⟨H,a,b,c,h,n,hu,nu,l,v⟩ := splitFour e size f q u j
  have pa := l a (by simp)
  have pb := l b (by simp)
  have pc := l c (by simp)
  have m (x : G) := minCube e H h n (tr f x) (shiftCube f q x)
  have ea (x) := emptySide e H h n f q x a u hu nu pa
  have eb (x) := emptySide e H h n f q x b u hu nu pb
  have ec (x) := emptySide e H h n f q x c u hu nu pc
  rcases m a with A|A
  · have hb := eb a A
    have hc := ec a A
    omega
  rcases m b with B|B
  · have hb := ea b B
    have hc := ec b B
    omega
  rcases m c with C|C
  · have hb := ea c C
    have hc := eb c C
    omega
  have ab := same e H h n f q a b A B (by omega)
  have bc := same e H h n f q b c B C (by omega)
  omega
end
end Low
