module
public import Four32

/-! Class sizes inside a given parent. The equivalence here is the full
coordinate permutation relation, even though the count fixes the ambient
parent. Transport of the all-ones word forces it to be preserved. -/
@[expose] public section
namespace ThreeWeight.General.Sharp32
open scoped Classical
noncomputable section

theorem class_size (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (C : Space 32) (hc : IsComplement D C) :
    Nat.card {E : Space 32 // IsComplement D E ∧ Equivalent E C} =
      if zeros C = 0 then 992 else 32 := by
  obtain ⟨hw,hn⟩ := complement_spec D hd hk C hc
  have f : (fun E : Space 32 => IsComplement D E ∧ Equivalent E C) =
      (fun E : Space 32 => IsComplement D E ∧ zeros E = zeros C) := by
    funext E
    apply propext
    constructor
    · rintro ⟨h,e⟩
      exact ⟨h,e.zeros⟩
    rintro ⟨h,z⟩
    obtain ⟨he,ke⟩ := complement_spec D hd hk E h
    refine ⟨h,(equivalence_criterion _ _ he ke hw hn).mpr ⟨?_,z⟩⟩
    rw [h.2,hc.2]
    exact ⟨Equiv.refl _,fun _ => Iff.rfl⟩
  rw [f]
  have top := zeros_le_one C hw hn
  by_cases h : zeros C = 0
  · rw [h,ite_eq_left rfl]
    exact (selfComplementary D hd hk).2.2.2
  rw [ite_eq_right h,show zeros C = 1 by omega]
  exact (selfComplementary D hd hk).2.2.1

end
end ThreeWeight.General.Sharp32
