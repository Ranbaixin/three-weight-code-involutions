module
public import Peer32LinearChain

/-! The two parent stabilizers generate the full affine group on 32 positions. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Sep32 Group32 Sharp32 Hyper32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

open Linear

private theorem saturation (G : Subgroup P) (h3 : isometries D3 ≤ G)
    (h5 : ∀ p ∈ isometries D5, matchPerm⁻¹ * p * matchPerm ∈ G) :
    Nat.card affine = 319979520 ∧ affine ≤ G := by
  let H := affine ⊓ G
  have h : H ≤ affine := inf_le_left
  have d : isometries D3 ≤ H := le_inf in_affine h3
  have r : R ∈ H := d stable3
  have s : mate ∈ H :=
    ⟨affine.mul_mem (affine.mul_mem (affine.inv_mem match_mem) (h r)) match_mem,
      h5 R stable5⟩
  have at16 := step H h 16 (route H r s 4) (by unfold Stage; decide +kernel) (last H)
  have at8 := step H h 8 (route H r s 3) (by unfold Stage; decide +kernel) at16
  have at4 := step H h 4 (route H r s 2) (by unfold Stage; decide +kernel) at8
  have at2 := step H h 2 (route H r s 1) (by unfold Stage; decide +kernel) at4
  have at1 := step H h 1 (route H r s 0) (by unfold Stage; decide +kernel) at2
  have full : Bound H 0 319979520 :=
    step H h 0 (origin H d) (by unfold Stage; decide +kernel) at1
  have vacuous (p : P) : ∀ x : I, x.val < 0 → p x = x :=
    fun _ lt => (Nat.not_lt_zero _ lt).elim
  have card : Nat.card (Flags 0) = Nat.card affine :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun p => and_iff_left (vacuous p)))
  exact ⟨card.symm.trans full.1,fun p hp => (full.2 ⟨p,hp,vacuous p⟩).2⟩

theorem affine_size : Nat.card affine = 319979520 :=
  (saturation ⊤ le_top (fun _ _ => trivial)).1

theorem affine_bound (G : Subgroup P) (h3 : isometries D3 ≤ G)
    (h5 : ∀ p ∈ isometries D5, matchPerm⁻¹ * p * matchPerm ∈ G) : affine ≤ G :=
  (saturation G h3 h5).2

end
end ThreeWeight.General.Peer32
