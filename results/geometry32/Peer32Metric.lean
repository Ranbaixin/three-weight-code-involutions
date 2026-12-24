module
public import Peer32MetricTable
public import Peer32Size

/-! Every opposite parent except the one with common parameter has a five-edge path. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open scoped Classical

theorem covered (E : Space 32) (e : Peer32.orbit D5 E) (v : E ≠ D5) :
    ∃ r : Witness, ∃ a i, r.reach a i = E := by
  let : Finite (Space 32) := Hyper32.finite_spaces
  obtain ⟨S,sm,vis⟩ := part0_425
  have miss : D5 ∉ S := by
    intro x
    obtain ⟨r,_,_,a,i,k⟩ := vis _ x
    exact r.nontrivial a i k
  let U := insert D5 S
  have all (x : U) : Peer32.orbit D5 x.val := by
    rcases Finset.mem_insert.mp x.property with h|h
    · rw [h]
      exact Peer32.orbit.of_id _
    obtain ⟨r,_,_,a,i,k⟩ := vis _ h
    rw [← k]
    exact r.label a i
  let f : U → {D : Space 32 // Peer32.orbit D5 D} := fun x => ⟨x.val,all x⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun D : {D : Space 32 // Peer32.orbit D5 D} => D.val) h)
  have mass : Nat.card {D : Space 32 // Peer32.orbit D5 D} ≤ Nat.card U := by
    rw [orbit_count (A:=D5) (.inr rfl),Nat.card_eq_fintype_card,Fintype.card_coe]
    dsimp [U]
    rw [Finset.card_insert_of_notMem miss,sm]
  obtain ⟨x,hx⟩ := (inj.bijective_of_nat_card_le mass).2 ⟨E,e⟩
  have q : x.val = E := congrArg Subtype.val hx
  have y : E ∈ U := q ▸ x.property
  obtain ⟨r,_,_,h⟩ := vis E ((Finset.mem_insert.mp y).resolve_left v)
  exact ⟨r,h⟩

end
end ThreeWeight.General.Peer32.Metric

namespace ThreeWeight.General.Peer32
open Sep32

theorem five_steps (E : Space 32) (h : Peer32.orbit D5 E) (e : E ≠ D5) :
    ∃ U V W X : Space 32, Across D3 U ∧ Across U V ∧ Across V W ∧ Across W X ∧ Across X E := by
  obtain ⟨r,a,i,rfl⟩ := Metric.covered E h e
  exact r.visit a i

theorem rotate_moves (E : Space 32) (h : Peer32.orbit D5 E) (e : E ≠ D5) :
    R ∉ isometries E := by
  obtain ⟨r,a,i,rfl⟩ := Metric.covered E h e
  exact r.move_R a i

theorem small_stab (E : Space 32) (h : Peer32.orbit D5 E) (e : E ≠ D5) :
    ¬ isometries D3 ≤ isometries E :=
  fun i => rotate_moves E h e (i stable3)

end ThreeWeight.General.Peer32
