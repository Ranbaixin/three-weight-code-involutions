module
public import PairFamily

/-! Pass to the critical rank without preserving any restrictions on columns. -/
@[expose] public section
namespace ThreeWeight.General.Pairs
variable {n : ℕ}

lemma critical_subcode (C : Space n) (k : ℕ) (h : k ≤ Module.finrank (ZMod 2) C) :
    ∃ D : Space n, D ≤ C ∧ Module.finrank (ZMod 2) D = k := by
  have e : Module.finrank (ZMod 2) (Fin k → ZMod 2) = k := by
    rw [Module.finrank_pi,Fintype.card_fin]
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp (e.le.trans h)
  refine ⟨LinearMap.range (C.subtype.comp f), ?_,?_⟩
  · exact (LinearMap.range_comp_le_range f C.subtype).trans C.range_subtype.le
  · exact (LinearMap.finrank_range_of_inj (f := C.subtype.comp f)
      (C.subtype_injective.comp hf)).trans e

theorem pair_min (C : Space n) : 0 ≤ pairs C := by
  unfold pairs
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split <;> simp

end ThreeWeight.General.Pairs
