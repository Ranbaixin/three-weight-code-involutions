module
public import SliceRank
public import PlaneClosed

/-! Only normalization for genuine spectra is needed by the code problem. -/
@[expose] public section
namespace ThreeWeight.Unrestricted

theorem spectrum_covered : SpectrumCover := by
  intro g s
  obtain ⟨u,ne,b,r⟩ := rank_two_exists g s.pm s.cubic s.total
  obtain ⟨e,eq⟩ := s.plane_normal (u := u) ⟨ne,b,r⟩
  exact ⟨0,e,0,fun x => by rw [add_zero]; exact eq x⟩

theorem no_finite_instance : ¬ FiniteInstance := by
  rw [finite_iff_spectrum_model spectrum_covered]
  exact no_columns

theorem projective_eight :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 := maximum_iff.mpr no_finite_instance

end ThreeWeight.Unrestricted
