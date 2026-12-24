module
public import Hyper32Fill

/-! Classification by transversals, with and without the all-one word. -/
@[expose] public section
namespace ThreeWeight.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32

open Hit32 (transversals invariant)

theorem nine_exists (C : Space 32) (h : Eligible C) :
    ∃ i : Fin 9, Equivalent C (nine i) := by
  have surj : Function.Surjective slot := by
    rintro (i|i)
    · exact (show ∀ j : Fin 4, ∃ k : Fin 9, slot k = .inl j by decide +kernel) i
    · exact (show ∀ j : Fin 5, ∃ k : Fin 9, slot k = .inr j by decide +kernel) i
  obtain ⟨u,e⟩ := covers C h
  obtain ⟨i,rfl⟩ := surj u
  exact ⟨i,e⟩

theorem nine_classes :
    ∃ R : Fin 9 → Space 32,
      (∀ i, Eligible (R i) ∧ transversals (R i) = score i) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Space 32, Eligible C → ∃! i, Equivalent C (R i) := by
  refine ⟨nine,fun i => ⟨valid _,nine_score i⟩,nine_unique,?_⟩
  intro C h
  obtain ⟨i,he⟩ := nine_exists C h
  exact ⟨i,he,fun j hj => nine_unique j i (hj.symm.trans he)⟩

theorem classification {C E : Space 32} (hc : Eligible C) (he : Eligible E) :
    Equivalent C E ↔ transversals C = transversals E := by
  refine ⟨invariant,fun h => ?_⟩
  obtain ⟨i,hi⟩ := nine_exists C hc
  obtain ⟨j,hj⟩ := nine_exists E he
  rw [invariant hi,invariant hj,nine_score,nine_score] at h
  obtain rfl := score_injective h
  exact hi.trans hj.symm

theorem classified (C : Space 32) (h : Eligible C) (i : Fin 9) :
    Equivalent C (nine i) ↔ transversals C = score i := by
  rw [classification h (E := nine i) (valid (slot i)),nine_score]

theorem by_radius (C : Space 32) (hc : far C) (kc : Module.finrank B C = 10) :
    Eligible C ↔ ∃ y : W, distance C y = 12 :=
  ⟨fun h => (radius_iff_extension _ hc kc).mpr h.2.2,
    fun h => ⟨hc,kc,(radius_iff_extension _ hc kc).mp h⟩⟩

theorem five_classes :
    ∃ R : Fin 5 → Space 32,
      (∀ i, Eligible (R i) ∧ ones ∈ R i) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Space 32, Eligible C → ones ∈ C → ∃! i, Equivalent C (R i) := by
  refine ⟨model,model_spec,model_distinct,?_⟩
  intro C h ho
  obtain ⟨i,he⟩ := containing C h ho
  exact ⟨i,he,fun j hj => model_distinct j i (hj.symm.trans he)⟩


end
end ThreeWeight.General.Hyper32
