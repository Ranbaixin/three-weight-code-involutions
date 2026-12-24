module
public import Peer32Path
public import Peer32Size

/-! Paths to both sides of the component containing the standard parents. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

open Group32 Relation

variable {A B D E : Space 32} {p : P}

/-- Opposite standard types, with the same coordinate labelling. -/
def Poles (A B : Space 32) : Prop :=
  (A = D3 ∧ B = D5) ∨ (A = D5 ∧ B = D3)

theorem Poles.flip (s : Poles A B) : Poles B A := by
  rcases s with ⟨a,b⟩|⟨a,b⟩
  · exact .inr ⟨b,a⟩
  · exact .inl ⟨b,a⟩

theorem Poles.std (s : Poles A B) : Standard A :=
  s.elim (fun h => .inl h.1) (fun h => .inr h.1)

theorem Poles.opt (s : Poles A B) : Optimal A := by
  rcases s.std with rfl|rfl
  · exact opt3
  · exact opt5

theorem Poles.groups (s : Poles A B) : isometries A = isometries B := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact common_group card3 card5
  · exact (common_group card3 card5).symm

theorem Poles.distinct (s : Poles A B) : A ≠ B := by
  have ne : D3 ≠ D5 := fun h => inequivalent (by rw [h]; exact Equivalent.refl D5)
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne
  · exact ne.symm

theorem Poles.part (s : Poles A B) : basePart D ↔ orbit A D ∨ orbit B D := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact or_comm

theorem orbit.opt (a : orbit A D) (h : Optimal A) : Optimal D := h.transfer a.equiv

theorem orbit.cross (a : orbit A D) (s : Poles A B) (h : Across D E) : orbit B E := by
  rcases (s.part).mp (step_part (s.part.mpr (.inl a)) h) with b|b
  · exact (h.2 (a.equiv.symm.trans b.equiv)).elim
  · exact b

theorem alternative (E : Space 32) (h : Optimal D) : ∃ U, Across D U ∧ U ≠ E := by
  let T := {U : Space 32 // Across D U}
  have c : Nat.card T = 31 := (degrees D h.1 h.2).2.1
  let : Finite T := Nat.finite_of_card_ne_zero (by omega)
  by_contra no
  have one (v : T) : v.val = E := by
    by_contra ne
    exact no ⟨v.val,v.property,ne⟩
  have u : Subsingleton T := ⟨fun v w => Subtype.ext ((one v).trans (one w).symm)⟩
  have x := Nat.card_le_card_of_injective (fun _ : T => (0 : Fin 1))
    (fun a b _ => u.elim a b)
  rw [Nat.card_fin] at x
  omega

/-- The sole finite path-coverage obligation used by the metric argument. -/
def Five : Prop := ∀ E : Space 32, orbit D5 E → E ≠ D5 → Walk 5 D3 E

theorem opposite_five (h : Five) (s : Poles A B) (r : orbit B E) (ne : E ≠ B) :
    Walk 5 A E := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h E r ne
  obtain ⟨p,hp,u⟩ := r
  have a : acted D5 p⁻¹ ≠ D5 := by
    intro e
    have t : p⁻¹ ∈ isometries D5 := by
      have b := act D5 p⁻¹
      rw [e] at b
      exact b
    rw [← common_group card3 card5] at t
    exact ne (carries_unique_image u ((isometries D3).inv_mem_iff.mp t))
  have path := (h _ ⟨_,affine.inv_mem hp,act _ _⟩ a).flip.map p
  rwa [← acted_mul,inv_mul_cancel,acted_id,fixed u] at path

theorem same_six (h : Five) (s : Poles A B) (r : orbit A E) : Walk 6 A E := by
  obtain ⟨U,a,n⟩ := alternative B (r.opt s.opt)
  exact (opposite_five h s (r.cross s a) n).tail a.flip

theorem poles_seven (h : Five) (s : Poles A B) : Walk 7 A B := by
  obtain ⟨U,a,_⟩ := alternative A s.flip.opt
  have u : orbit A U := (orbit.of_id B).cross s.flip a
  exact (same_six h s u).tail a.flip

theorem other_close (h : Five) (s : Poles A B) (r : basePart E) (n : E ≠ B) :
    ∃ k ≤ 6, Walk k A E := by
  rcases s.part.mp r with a|a
  · exact ⟨6,le_rfl,same_six h s a⟩
  · exact ⟨5,by decide,opposite_five h s a n⟩

end
end ThreeWeight.General.Peer32
