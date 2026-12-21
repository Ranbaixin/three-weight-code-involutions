module
public import Certificate
import all Reduction
import all Moments
import Mathlib.Tactic.NormNum

/-! A narrower classification target. The parameters in this file are
mathematical premises. No enumeration result is assumed as an axiom. -/
@[expose] public section
namespace ThreeWeight.Unrestricted
open Finset Bias
open scoped Classical

/-- Restrict to the actual sign spectrum, and mark a nonzero derivative
with the small polar codimension obtained from the correlation bound. -/
def Marked (g : V → ℤ) (u : V) (n : ℕ) : Prop :=
  u ≠ 0 ∧ ac g u = (if n = 32 then 128 else 256) ∧
    Fintype.card (rad (diff g u)) = n

def ClassifyAt (n : ℕ) : Prop :=
  ∀ g : V → ℤ, Spectrum g → ∀ u, Marked g u n → Covered g

def SpectrumCover : Prop := ∀ g, Spectrum g → Covered g

theorem SpectrumCover.of_full (c : Coverage) : SpectrumCover :=
  fun g s => c g s.pm s.cubic s.total

theorem SpectrumCover.of_marked (a : ClassifyAt 32) (b : ClassifyAt 128) : SpectrumCover := by
  intro g s
  obtain ⟨u,hu,h|h⟩ := s.small_radical_codimension
  · exact a g s u ⟨hu,h⟩
  · exact b g s u ⟨hu,h⟩

theorem finite_iff_spectrum_model (cov : SpectrumCover) :
    FiniteInstance ↔ ∃ A : Generator, Lift model A := by
  constructor
  · rintro ⟨g,A,s,h⟩
    obtain ⟨e,k⟩ := s.normalize (cov g s)
    exact ⟨_,h.change e k⟩
  rintro ⟨A,h⟩
  apply exists_iff.mp
  refine ⟨A.range,?_,⟨?_,?_⟩,h.allowed model_sign⟩
  · rw [LinearMap.finrank_range_of_inj (h.injective model_sign),Module.finrank_fin_fun]
  · intro i
    obtain ⟨x,hx⟩ := h.full i
    exact ⟨⟨A x,x,rfl⟩,hx⟩
  · intro i j ne
    obtain ⟨x,hx⟩ := h.separate i j ne
    exact ⟨⟨A x,x,rfl⟩,hx⟩

theorem exclude_nine (cov : SpectrumCover) (no : NoColumns) :
    ¬∃ C : Code, Module.finrank (ZMod 2) C = 9 ∧ Projective C ∧ AllowedWeights C := by
  rw [exists_iff,finite_iff_spectrum_model cov]
  exact no

theorem sharp (cov : SpectrumCover) (no : NoColumns) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  rw [maximum_iff,finite_iff_spectrum_model cov]
  exact no

theorem sharp_three (cov : SpectrumCover) (no : NoColumns) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  constructor
  · obtain ⟨d,_,w,_⟩ := Example8.example_spec
    exact ⟨_,Example8.projective,w,Example8.realizes,d⟩
  rintro _ ⟨C,pr,hw,_,rfl⟩
  exact (sharp cov no).2 ⟨C,pr,hw,rfl⟩

end ThreeWeight.Unrestricted
