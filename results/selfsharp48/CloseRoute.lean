module
public import Columns
public import FrequencyCut

/-! Each remaining classification premise concerns actual generators only. -/
@[expose] public section
namespace ThreeWeight.Unrestricted

theorem finite_exclusion (hp : ClassifyPlane) (hf : ClassifyFour) : ¬FiniteInstance := by
  rintro ⟨g,A,s,h⟩
  obtain ⟨e,k⟩ := s.normalize (reduce_classification hp hf s h)
  exact no_columns ⟨_,h.change e k⟩

theorem nine_of_classes (hp : ClassifyPlane) (hf : ClassifyFour) :
    ¬∃ C : Code, Module.finrank (ZMod 2) C = 9 ∧ Projective C ∧ AllowedWeights C := by
  rw [exists_iff]
  exact finite_exclusion hp hf

theorem maximum_of_classes (hp : ClassifyPlane) (hf : ClassifyFour) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  maximum_iff.mpr (finite_exclusion hp hf)

theorem three_of_classes (hp : ClassifyPlane) (hf : ClassifyFour) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  constructor
  · obtain ⟨d,_,w,_⟩ := Example8.example_spec
    exact ⟨_,Example8.projective,w,Example8.realizes,d⟩
  rintro _ ⟨C,pr,hw,_,rfl⟩
  exact (maximum_of_classes hp hf).2 ⟨C,pr,hw,rfl⟩

end ThreeWeight.Unrestricted
