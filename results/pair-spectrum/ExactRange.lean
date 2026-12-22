module
public import FirstRank
public import Family

/-! The column-unrestricted maximum and all projective dimensions with three weights. -/
@[expose] public section
namespace ThreeWeight.General.Pairs

theorem maximum (u t n : ℕ) (hu : 3 ≤ u) (ht : t = 2^u) (hn : n = t*(t-1)) :
    IsGreatest {k | ∃ C : Space n, Module.finrank (ZMod 2) C = k ∧ profile t n C} (3*u) := by
  obtain ⟨C,dim,hw,_⟩ := family u t n hu ht hn (3*u) (by omega) le_rfl
  refine ⟨⟨C,dim,hw⟩,?_⟩
  rintro k ⟨D,rfl,h⟩
  exact bound u t n hu ht hn D h

theorem spectrum (u t n : ℕ) (hu : 3 ≤ u) (ht : t = 2^u) (hn : n = t*(t-1))
    (k : ℕ) :
    (∃ C : Space n, Module.finrank (ZMod 2) C = k ∧ profile t n C ∧
      distinct C ∧ allThree t n C) ↔ 2*u < k ∧ k ≤ 3*u := by
  constructor
  · rintro ⟨C,rfl,ok,d,h⟩
    exact ⟨first_rank u t n hu ht hn C ok d h,bound u t n hu ht hn C ok⟩
  rintro ⟨lo,hi⟩
  exact family u t n hu ht hn k lo hi

end ThreeWeight.General.Pairs
