module
public import FourthSide
public import AxisBasis
import all Moments
import Mathlib.Tactic.Ring

/-! Canonical coordinates without translations. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Eight
open Finset Bias Slice
open scoped Classical
set_option maxHeartbeats 2800000

abbrev Nine := Space B3 B3
noncomputable def standard := pattern leftBit rightBit leftBit rightBit
def Canonical (g : V → ℤ) : Prop := ∃ e : Nine ≃+ V, ∀ z, g (e z) = standard z

variable {g : V → ℤ} {a b l : Frequency} {u : V}

theorem pole_map {X : Type} [AddCommGroup X] (f : B3 ≃+ X) (z : B3) :
    pole (f z) = pole z := by
  simp [pole]

theorem Framed.canonical (h : Framed g u a b l) (s : Spectrum g) (d : PlaneData g u a b) :
    Canonical g := by
  obtain ⟨U,W,n,m,e,p,q,A,B,C,D,fr⟩ := h
  obtain ⟨E,he⟩ := fr.uniform s d n m
  obtain ⟨i,hi,ki⟩ := axes n (fun x => Subtype.ext (Subtype.ext (dbl _))) fr.chA fr.chC fr.sep.1
  obtain ⟨j,hj,kj⟩ := axes m (fun x => Subtype.ext (Subtype.ext (dbl _))) fr.chB fr.chD fr.sep.2
  let T : Nine ≃+ Space U W := (i.prodCongr j).prodCongr (AddEquiv.refl _)
  refine ⟨T.trans E,?_⟩
  rintro ⟨⟨x,y⟩,v⟩
  change g (E ((i x,j y),v)) = _
  rw [he]
  simp only [standard,pattern,first,mixed,pole_map,hi,hj,ki,kj]

theorem Canonical.equivalent {f : V → ℤ} (h : Canonical g) (k : Canonical f) :
    ∃ e : Change, ∀ x, g (e x) = f x := by
  obtain ⟨E,he⟩ := h
  obtain ⟨F,hf⟩ := k
  let T := F.symm.trans E
  let e : Change := { T with
    map_smul' := by
      intro c x
      rcases bit_cases c with rfl|rfl <;> simp }
  refine ⟨e,fun x => ?_⟩
  change g (E (F.symm x)) = _
  rw [he,← hf,F.apply_symm_apply]

end ThreeWeight.Unrestricted.Eight

