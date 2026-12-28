module
public import Hit32Check0
public import Hit32Check1
public import Hit32Check2
public import Hit32Check3
public import Hit32Geometry

/-! A scalar invariant which distinguishes all four classes of complements. -/
@[expose] public section
namespace ThreeWeight.General.Hit32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Odd32 (I idx load digits xor_add join addTable digits_add pop pop_eq)
open Sharp32.Orbit32

def labels : Fin 4 → ℕ := ![230,930,305,1085]

theorem by_index (i : Fin 4) : transversals (rep i) = labels i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact Check0.answer
  · exact Check1.answer
  · exact Check2.answer
  · exact Check3.answer

theorem complete {C E : Space 32} (hc : Allowed C) (kc : Module.finrank (ZMod 2) C = 10)
    (he : Allowed E) (ke : Module.finrank (ZMod 2) E = 10) :
    Equivalent C E ↔ transversals C = transversals E := by
  refine ⟨invariant,fun h => ?_⟩
  obtain ⟨i,hi⟩ := rep_covers C hc kc
  obtain ⟨j,hj⟩ := rep_covers E he ke
  rw [invariant hi,invariant hj,by_index,by_index] at h
  have inj : ∀ i j : Fin 4, labels i = labels j → i = j := by decide +kernel
  obtain rfl := inj i j h
  exact hi.trans hj.symm

theorem spectrum (t : ℕ) :
    (∃ C : Space 32, Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧ transversals C = t) ↔
    t = 230 ∨ t = 305 ∨ t = 930 ∨ t = 1085 := by
  constructor
  · rintro ⟨C,hc,kc,rfl⟩
    obtain ⟨i,hi⟩ := rep_covers C hc kc
    rw [invariant hi,by_index]
    exact (show ∀ i : Fin 4, labels i = 230 ∨ labels i = 305 ∨ labels i = 930 ∨
      labels i = 1085 by decide +kernel) i
  · have realize (i : Fin 4) : ∃ C : Space 32, Allowed C ∧
        Module.finrank (ZMod 2) C = 10 ∧ transversals C = labels i :=
      ⟨rep i,(rep_spec i).2.1,(rep_spec i).2.2.1,by_index i⟩
    rintro (rfl|rfl|rfl|rfl)
    · exact realize 0
    · exact realize 2
    · exact realize 1
    · exact realize 3

theorem zero_criterion (C : Space 32) (hc : Allowed C) (kc : Module.finrank (ZMod 2) C = 10) :
    zeros C = 1 ↔ 930 ≤ transversals C := by
  obtain ⟨i,hi⟩ := rep_covers C hc kc
  rw [hi.zeros,invariant hi,by_index,(rep_spec i).2.2.2]
  exact (show ∀ i : Fin 4, i.val % 2 = 1 ↔ 930 ≤ labels i by decide +kernel) i


end
end ThreeWeight.General.Hit32
