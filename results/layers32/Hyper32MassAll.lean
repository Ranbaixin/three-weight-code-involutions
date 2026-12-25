module
public import Hyper32MassBound
public import Hyper32MassTransfer

/-! Hyperplane census for any distance-twelve eleven-dimensional parent. -/
@[expose] public section
namespace ThreeWeight.General.Hyper32
open Sharp32 Sep32 Sharp32.Orbit32 Group32
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

/-- Hyperplanes split according to whether they contain the constant word.
The counts are on labelled positions, before passing to any equivalence relation. -/
theorem all_hyperplanes (D : Space 32) (hd : Deep32.far D) (hk : Module.finrank B D = 11) :
    Nat.card {C : Space 32 // Member D C} = 1023 ∧
    Nat.card {C : Space 32 // IsComplement D C} = 1024 ∧
    Nat.card {C : Space 32 // C ≤ D ∧ Module.finrank B C = 10} = 2047 := by
  have extD := Parent32.forced D hd hk
  have members : Nat.card {C : Space 32 // Member D C} = 1023 := by
    rcases parent_exhaustion D extD hk with h|h
    · exact (members_congr h).trans (count_internal rows3 good3)
    · exact (members_congr h).trans (count_internal rows5 good5)
  have others := (selfComplementary D extD hk).2.1
  refine ⟨members,others,?_⟩
  let : Finite (Space 32) := finite_spaces
  let H := {C : Space 32 // C ≤ D ∧ Module.finrank B C = 10}
  let A := {C : Space 32 // Member D C}
  let B' := {C : Space 32 // IsComplement D C}
  let f : A ⊕ B' → H := Sum.elim
    (fun x => ⟨x.val,x.property.1,x.property.2.1⟩)
    (fun y => ⟨y.val,y.property.le,(complement_spec D extD hk _ y.property).2⟩)
  have sep (x : A) (y : B') (e : x.val = y.val) : False :=
    y.property.avoids (e ▸ x.property.2.2)
  have inj : Function.Injective f := by
    rintro (x|y) (x'|y') h
    · have e : x = x' := Subtype.ext (congrArg (fun v : H => v.val) h)
      rw [e]
    · exact (sep x y' (congrArg Subtype.val h)).elim
    · exact (sep x' y (congrArg Subtype.val h.symm)).elim
    · have e : y = y' := Subtype.ext (congrArg (fun v : H => v.val) h)
      rw [e]
  have sur : Function.Surjective f := by
    rintro ⟨C,le,k⟩
    by_cases o : ones ∈ C
    · exact ⟨.inl ⟨C,le,k,o⟩,rfl⟩
    have g : line ≤ D := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr extD.1)
    have h : extension C = D :=
      Submodule.eq_of_le_of_finrank_eq (sup_le le g) (by rw [extension_finrank C o,k,hk])
    exact ⟨.inr ⟨C,(disjoint_line_iff C).mpr o,h⟩,rfl⟩
  have e := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Nat.card_sum] at e
  exact e.symm.trans (congrArg₂ Nat.add members others)

end
end ThreeWeight.General.Hyper32
