module
public import Hyper32MassTransfer

/-! Lift equivalences between hyperplanes to automorphisms of the fixed parent. -/
@[expose] public section
namespace ThreeWeight.General.Hyper32
open Sharp32 Sep32 Sharp32.Orbit32 Group32
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000


/-- One or two parents of the prescribed type are possible here. To get the
second one, use an automorphism of C which does not preserve D. -/
theorem movable {D C E : Space 32} (hc : C ≤ D) (he : E ≤ D)
    (h : parentsIn D C = 1 ∨ (parentsIn D C = 2 ∧
      ∃ q : P, Carries C C q ∧ ¬ Carries D D q))
    (eq : Equivalent C E) :
    ∃ p : P, Carries D D p ∧ Carries C E p := by
  let A := {K : Space 32 // Equivalent K D ∧ C ≤ K}
  let d : A := ⟨D,Equivalent.refl _,hc⟩
  obtain ⟨p,hp⟩ := eq
  have g : Carries C E p := hp
  let F := D.map (pull p⁻¹).toLinearMap
  have hf : Carries D F p⁻¹ := mem_map_pull p⁻¹ D
  let f : A := ⟨F,Equivalent.symm ⟨_,hf⟩,le_image g.symm hf he⟩
  have back : Carries f.val D p := by
    have hb := hf.symm
    rwa [inv_inv] at hb
  by_cases same : f = d
  · rw [same] at back
    exact ⟨p,back,g⟩
  rcases h with one|⟨two,q,hq,ne⟩
  · exact (same ((Nat.card_eq_one_iff_unique.mp one).1.elim f d)).elim
  let G := D.map (pull q).toLinearMap
  have hg : Carries D G q := mem_map_pull q D
  let k : A := ⟨G,Equivalent.symm ⟨_,hg⟩,le_image hq hg hc⟩
  have move : k ≠ d := by
    intro e
    have h' : Carries D k.val q := hg
    rw [e] at h'
    exact ne h'
  obtain ⟨x,_,hx⟩ := (Nat.card_eq_two_iff' d).mp two
  have e : k = f := (hx _ move).trans (hx _ same).symm
  have toF : Carries D f.val q := by rw [← e];exact hg
  exact ⟨q*p,toF.trans back,hq.trans g⟩

end
end ThreeWeight.General.Hyper32
