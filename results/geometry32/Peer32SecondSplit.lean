module
public import Peer32OverlapCount

/-! Universal 310+310 split and failure of distance regularity at radius two. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Sep32 Sharp32 Layer
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem overlap_equiv (f : Equiv.Perm (Space 32))
    (h : ∀ X Y, Across X Y ↔ Across (f X) (f Y)) (D E : Space 32) :
    overlap D E = overlap (f D) (f E) :=
  Nat.card_congr (Equiv.subtypeEquiv f (fun K => and_congr (h D K) (h E K)))

theorem second_split (D : Space 32) (d : Optimal D) :
    Nat.card {E : Space 32 // Shell 2 D E ∧ overlap D E = 1} = 310 ∧
    Nat.card {E : Space 32 // Shell 2 D E ∧ overlap D E = 2} = 310 ∧
    ∀ E, Shell 2 D E → overlap D E = 1 ∨ overlap D E = 2 := by
  obtain ⟨f,e,h⟩ := homogeneous D D3 d opt3
  have sh (E) : Shell 2 D E ↔ Shell 2 D3 (f E) := by
    rw [← e]
    exact and_congr (Walk.through f h)
      (forall_congr' (fun _ => imp_congr (Walk.through f h) Iff.rfl))
  have ov (E) : overlap D E = overlap D3 (f E) := by
    rw [← e]
    exact overlap_equiv f h D E
  have c (k : ℕ) : Nat.card {E : Space 32 // Shell 2 D E ∧ overlap D E = k} =
      Nat.card {E : Space 32 // Shell 2 D3 E ∧ overlap D3 E = k} :=
    Nat.card_congr (Equiv.subtypeEquiv f (fun E => and_congr (sh E)
      (by rw [ov E])))
  refine ⟨(c 1).trans first_half,(c 2).trans second_half,fun E g => ?_⟩
  rw [ov]
  exact (pair_shell.mp ((sh E).mp g)).imp one_of_pair two_of_pair

theorem unequal_intersections (D : Space 32) (d : Optimal D) :
    ¬ ∃ m : ℕ, ∀ E, Shell 2 D E → overlap D E = m := by
  rintro ⟨m,h⟩
  obtain ⟨a,b,_⟩ := second_split D d
  have aa : 0 < Nat.card {E : Space 32 // Shell 2 D E ∧ overlap D E = 1} := by omega
  have bb : 0 < Nat.card {E : Space 32 // Shell 2 D E ∧ overlap D E = 2} := by omega
  obtain ⟨⟨X,p,q⟩⟩ := (Nat.card_pos_iff.mp aa).1
  obtain ⟨⟨Y,r,s⟩⟩ := (Nat.card_pos_iff.mp bb).1
  have hx := h X p
  have hy := h Y r
  omega

end
end ThreeWeight.General.Peer32
