module

public import ExcludeTwo
public import Cycles

/-! Sharp dimension in the presence of an automorphism with a common
cycle length greater than one on all forty-eight coordinates. -/
@[expose] public section
namespace ThreeWeight

theorem upper_with_zero_columns (C : Code) (hw : AllowedWeights C) (h : HasUniformCycles C) :
    Module.finrank (ZMod 2) C ≤ 8 := by
  have b := dimension_le_nine C hw
  by_contra! big
  have dim : Module.finrank (ZMod 2) C = 9 := by omega
  obtain ⟨p,hp,cube,free⟩ := three_cycles_of_nine hw h dim
  exact three_cycles_excluded C dim hw p hp cube free

theorem dimension_at_most_eight (C : Code) (h : SymmetricCode C) :
    Module.finrank (ZMod 2) C ≤ 8 :=
  upper_with_zero_columns C h.2.1 h.2.2

theorem maximum_including_zero_columns :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ HasUniformCycles C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  constructor
  · obtain ⟨C,h,dim⟩ := attained
    exact ⟨C,h.2.1,h.2.2,dim⟩
  rintro _ ⟨C,hw,h,rfl⟩
  exact upper_with_zero_columns C hw h

/-- Both attainment and optimality, with no external certificate hypotheses. -/
theorem maximum_dimension_eight :
    IsGreatest {k : ℕ | ∃ C : Code, SymmetricCode C ∧ Module.finrank (ZMod 2) C = k} 8 := by
  refine ⟨attained, ?_⟩
  rintro _ ⟨C,h,rfl⟩
  exact dimension_at_most_eight C h

end ThreeWeight
