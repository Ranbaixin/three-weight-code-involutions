module
public import Clique32

@[expose] public section
namespace ThreeWeight.General.Clique32
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def RowConstraints (a b c d e : ℕ) : Prop :=
  a ∈ reps ∧ b < c ∧ c < d ∧ d < e ∧ a ^^^ b ^^^ c ^^^ d ^^^ e = 1023 ∧
  Valid a ∧ Valid b ∧ Valid c ∧ Valid d ∧ Valid e ∧
  Valid (a ^^^ b) ∧ Valid (a ^^^ c) ∧ Valid (a ^^^ d) ∧ Valid (a ^^^ e) ∧
  Valid (b ^^^ c) ∧ Valid (b ^^^ d) ∧ Valid (b ^^^ e) ∧
  Valid (c ^^^ d) ∧ Valid (c ^^^ e) ∧ Valid (d ^^^ e)

instance (a b c d e : ℕ) : Decidable (RowConstraints a b c d e) := by
  unfold RowConstraints
  infer_instance

theorem constraints_iff {a b c d e : ℕ} :
    RowConstraints a b c d e ↔ (a,b,c,d,e) ∈ solutions := by
  constructor
  · rintro ⟨ha,hbc,hcd,hde,hs,_,hb,hc,hd,he,hab,hac,had,hae,hbc',hbd,hbe,hcd',hce,hde'⟩
    exact complete ha hbc hcd hde hs hb hc hd he hab hac had hae hbc' hbd hbe hcd' hce hde'
  · have ok : ∀ t ∈ solutions, RowConstraints t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
      decide +kernel
    exact ok (a,b,c,d,e)

theorem twelve_distinct : solutions.length = 12 ∧ solutions.Nodup := by decide +kernel

end ThreeWeight.General.Clique32
