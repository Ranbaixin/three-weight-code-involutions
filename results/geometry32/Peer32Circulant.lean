module
public import Peer32Thin

/-! Two-point rigidity of the local circulant by four invariant refinements. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

def RingIso (f : Equiv.Perm X) :=
  ∀ i j, signed (j-i) ↔ signed (f j - f i)

/-- A colour invariant. The modulus merely keeps the intermediate integers small. -/
def refineColour (c : X → ℕ) (i : X) :=
  (17 * c i + ∑ j : X, if signed (j-i) then c j ^ 2 else 0) % 4093

private def unpack (t : ℕ) (i : X) := (t >>> (12*i.val)) &&& 4095

private def c0 := unpack 4099
private def c1 := unpack 23490586339915938459081802942600487294204558421885703570573716241846357420523735437113412469015905415976820788
private def c2 := unpack 8724287109531627877230406577610322755675748972802104591364465464351915354462020880128919096128391821492802275626
private def c3 := unpack 8096737986654277217270786029245543261479606908318158747686225319105851428372607610612309914417380824431295916612
private def c4 := unpack 1942510815646130225570133147722664417226553266616065758954787368788325978701237695683371099278554146793864838115

theorem local_fixed {f : Equiv.Perm X} (p : RingIso f) (e : f 0 = 0) (u : f 1 = 1) :
    ∀ x, f x = x := by
  have step (c d : X → ℕ) (eq : ∀ i, refineColour c i = d i)
      (h : ∀ x, c (f x) = c x) (x : X) : d (f x) = d x := by
    rw [← eq,← eq,refineColour,refineColour,h x,
        ← Equiv.sum_comp f (fun j => if signed (j-f x) then c j ^ 2 else 0)]
    simp only [h,← p x]
  have a : ∀ x, c0 (f x) = c0 x := by
    have k : ∀ i : X, c0 i = if i = 0 then 3 else if i = 1 then 1 else 0 :=
      by decide +kernel
    intro i
    have e0 : f i = 0 ↔ i = 0 := by rw [← e,f.injective.eq_iff,e]
    have e1 : f i = 1 ↔ i = 1 := by rw [← u,f.injective.eq_iff,u]
    simp only [k,e0,e1]
  have a1 := step c0 c1 (by decide +kernel) a
  have a2 := step c1 c2 (by decide +kernel) a1
  have a3 := step c2 c3 (by decide +kernel) a2
  have a4 := step c3 c4 (by decide +kernel) a3
  have g : ∀ i j : X, c4 i = c4 j → i = j := by decide +kernel
  exact fun x => g _ _ (a4 x)

theorem local_linear {f : Equiv.Perm X} (p : RingIso f) (e : f 0 = 0) :
    signed (f 1) ∧ ∀ x : X, f x = f 1 * x := by
  have a := p 0 1
  rw [e,sub_zero,sub_zero] at a
  have h := a.mp (by decide +kernel)
  refine ⟨h,?_⟩
  have v : ∀ q : X, signed q → ∃ b : X, signed b ∧ b*q = 1 ∧ q*b = 1 :=
    by decide +kernel
  obtain ⟨b,hb,bq,qb⟩ := v _ h
  let g : Equiv.Perm X := {
    toFun := fun x => b * f x
    invFun := fun x => f.symm (f 1*x)
    left_inv := fun x => by dsimp only; rw [← mul_assoc,qb,one_mul,Equiv.symm_apply_apply]
    right_inv := fun x => by dsimp only; rw [Equiv.apply_symm_apply,← mul_assoc,bq,one_mul] }
  have k : RingIso g := by
    intro i j
    change _ ↔ signed (b * f j - b * f i)
    rw [← mul_sub,p i j]
    exact (by decide +kernel : ∀ q : X, signed q → ∀ t : X, signed t ↔ signed (q*t)) _ hb _
  have z : g 0 = 0 := by change b * f 0 = 0; rw [e,mul_zero]
  intro x
  have w : b * f x = x := local_fixed k z bq x
  conv_rhs => rw [← w,← mul_assoc,qb,one_mul]


end Squares

end
end ThreeWeight.General.Peer32
