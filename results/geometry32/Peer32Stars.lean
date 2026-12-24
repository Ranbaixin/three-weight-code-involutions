module
public import Peer32Square
public import Peer32Arcs

/-! The two stars at the standard edge and their rotations. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

variable {E : Space 32}

theorem left_zero : left 0 = acted D5 matchPerm := by
  rw [left,A,h_one,mul_one]

theorem right_zero : right 0 = D3 := by
  rw [right,B,h_one,one_mul,inv_mul_cancel,acted_id]

theorem left_edge (j : X) : Across D3 (left j) := by
  have g := edge35 1 j 0
  rwa [acted_id,step35,mul_one] at g

theorem right_edge (i : X) : Across (left 0) (right i) := by
  rw [left_zero]
  exact edge53 _ i

theorem left_all (g : Across D3 E) : ∃ j, E = left j := by
  rw [← acted_id D3] at g
  obtain ⟨j,t⟩ := neighbours35 g
  rw [step35,mul_one] at t
  exact ⟨j,t⟩

theorem right_all (g : Across (left 0) E) : ∃ i, E = right i := by
  rw [left_zero] at g
  exact neighbours53 g

theorem left_inj : Function.Injective left := by
  intro i j e
  apply advance_inj false 1
  change acted D5 (matchPerm * (h i 0 * 1)) = acted D5 (matchPerm * (h j 0 * 1))
  rwa [mul_one,mul_one]

theorem right_inj : Function.Injective right := by
  intro i j
  exact advance_inj true matchPerm

theorem left_shift (i j : X) : acted (left i) (h j 0) = left (i+j) := by
  unfold left A
  rw [← acted_mul,mul_assoc,h_mul,add_zero,show doublePower 0 = 1 from rfl,one_mul]

theorem right_shift (i j : X) : acted (right i) (B j) = right (i+j) := by
  unfold right B
  rw [← acted_mul,mul_assoc,mul_assoc, mul_inv_cancel_left,← mul_assoc (h i 0),
    h_mul,add_zero,show doublePower 0 = 1 from rfl,one_mul]

theorem keep_left (t : X) : acted D3 (h t 0) = D3 :=
  fixed (show Carries D3 D3 (h t 0) from h3 _ _)

theorem keep_right (t : X) : acted (left 0) (B t) = left 0 := by
  rw [left_zero,B,← acted_mul,mul_inv_cancel_left,acted_mul,
    fixed (show Carries D5 D5 (h t 0) from h5 _ _)]

abbrev Iso (f : Equiv.Perm (Space 32)) : Prop := ∀ D E, Across D E ↔ Across (f D) (f E)

theorem iso_move (p : P) : Iso (movement p) := by
  intro D E
  change Across D E ↔ Across (acted D p) (acted E p)
  refine ⟨fun g => g.map p,fun g => ?_⟩
  have w := g.map p⁻¹
  rwa [← acted_mul,← acted_mul,mul_inv_cancel,acted_id,acted_id] at w

/-- Distinct vertices with no common neighbour other than the specified root. -/
def Thin (D U V : Space 32) :=
  U ≠ V ∧ ∀ Z, Across U Z → Across V Z → Z = D

theorem move_thin {f : Equiv.Perm (Space 32)} (g : Iso f) (D U V : Space 32) :
    Thin D U V ↔ Thin (f D) (f U) (f V) := by
  constructor
  · rintro ⟨e,k⟩
    refine ⟨fun t => e (f.injective t),fun Z p q => ?_⟩
    obtain ⟨T,rfl⟩ := f.surjective Z
    exact congrArg f (k T ((g _ _).mpr p) ((g _ _).mpr q))
  · rintro ⟨e,k⟩
    exact ⟨fun t => e (congrArg f t),fun Z p q =>
      f.injective (k (f Z) ((g _ _).mp p) ((g _ _).mp q))⟩


end Squares

end
end ThreeWeight.General.Peer32
