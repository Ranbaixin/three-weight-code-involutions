module
public import ThreeSides
import all Moments
import Mathlib.Tactic.Ring

/-! Construct the three charts from the distinguished slice. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Eight
open Finset Bias Slice
open scoped Classical
set_option maxHeartbeats 2800000

variable {g : V → ℤ} {a b l : Frequency} {u x : V}

def Framed (g : V → ℤ) (u : V) (a b l : Frequency) : Prop :=
  ∃ (U W : AddSubgroup (subgroup a b l)),
    Fintype.card U = 8 ∧ Fintype.card W = 8 ∧
    ∃ (e : U × W ≃+ subgroup a b l), ∃ p q A B C D, Frame g u e p q A B C D

theorem get_frame (s : Spectrum g) (plane : PlaneData g u a b)
    (d : SliceData g u a b l x) : Framed g u a b l := by
  obtain ⟨U,W,n,m,e,p,hp,base⟩ := base_coord d
  have np : tag a b p ≠ 0 := by
    rw [hp]
    simpa [tag] using d.2.1
  obtain ⟨z,nz,zn⟩ := (by decide : ∀ t : B2, ∃ z : B2, z ≠ 0 ∧ z ≠ t) (tag a b x)
  obtain ⟨y,ya,yb⟩ := plane.1 z.1 z.2
  have ty : tag a b y = z := Prod.ext ya yb
  obtain ⟨q,A,B,tq,ha,hb,side⟩ :=
    side_coord s d n m e base (show tag a b y ≠ 0 by rw [ty]; exact nz) (by rw [ty]; exact zn)
  have h : BasisOK a b l u p q := by
    refine ⟨plane.2.1,plane.2.2.1,d.1,np,?_,?_⟩
    · rw [tq,ty]; exact nz
    rw [tq,ty,hp]; exact zn
  have nsum : tag a b (p+q) ≠ 0 := by
    rw [tag_add]
    exact tag_indep _ _ np h.nq h.npq
  have ne : tag a b (p+q) ≠ tag a b x := by
    rw [tag_add,← hp]
    exact fun t => h.nq (add_left_cancel (t.trans (add_zero _).symm))
  obtain ⟨v,C,D,hv,hc,hd,last⟩ := side_coord s d n m e base nsum ne
  exact ⟨U,W,n,m,e,p,q,A,B,C,D,fit_last s plane n m e h ha hb hc hd base side hv last⟩

end ThreeWeight.Unrestricted.Eight
