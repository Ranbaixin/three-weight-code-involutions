module
public import Peer32LinearShears

/-! Orbit witnesses for the pointwise stabilizers of the initial coordinate spans. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Sep32 Group32 Sharp32 Hyper32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace Linear

/-- Above each step the pivot can move to every point not fixed at that step. -/
def Ready (H : Subgroup P) (a : I) : Prop :=
  ∀ z : I, a ≤ z → ∃ q : P, q ∈ H ∧ (∀ x : I, x < a → q x = x) ∧ q a = z

theorem origin (H : Subgroup P) (h3 : isometries D3 ≤ H) : Ready H 0 := by
  intro z _
  have ex : ∃ y : I, z ≠ y := by
    by_cases h : z = 0
    · exact ⟨1,by rw [h]; decide⟩
    · exact ⟨0,h⟩
  obtain ⟨y,ne⟩ := ex
  obtain ⟨q,hq,h,_⟩ := images_pair D3 (.inl rfl) z y ne
  exact ⟨q,h3 hq,fun x hx => ((not_lt.mpr (Fin.zero_le x)) hx).elim,h⟩

def pivot (i : Fin 5) : I := 2 ^ i.val

private def highest (z : I) : Fin 5 :=
  if z < 2 then 0 else if z < 4 then 1 else if z < 8 then 2 else if z < 16 then 3 else 4

private def piece (m : I) (i j : Fin 5) : P :=
  if m.val.testBit j.val then shear i j else 1

private def changeBits (m : I) (i : Fin 5) : P :=
  piece m i 0 * piece m i 1 * piece m i 2 * piece m i 3 * piece m i 4

/-- Make the top bit of the target active, then use that bit to correct the others. -/
private def leap (i : Fin 5) (z : I) : P :=
  let j := highest z
  changeBits (z ^^^ shear i j (pivot i)) j * shear i j

private theorem leap_mem (H : Subgroup P) (r : R ∈ H) (s : mate ∈ H) (i : Fin 5) (z : I) :
    leap i z ∈ H := by
  have each (m : I) (a b : Fin 5) : piece m a b ∈ H := by
    unfold piece
    split
    · exact elementary H r s a b
    · exact H.one_mem
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (each _ _ 0)
    (each _ _ 1)) (each _ _ 2)) (each _ _ 3)) (each _ _ 4)) (elementary H r s i _)

private theorem shear_lower :
    ∀ i j : Fin 5, ∀ x : I, x < pivot i → shear i j x = x := by
  decide +kernel

private theorem pieces_lower (m : I) (i : Fin 5) (x : I) (hx : x < pivot i) :
    changeBits m i x = x := by
  have each (j : Fin 5) : piece m i j x = x := by
    unfold piece
    split
    · exact shear_lower i j x hx
    · rfl
  simp only [changeBits,Equiv.Perm.mul_apply,each]

private theorem leap_at :
    ∀ i : Fin 5, ∀ z : I, pivot i ≤ z → leap i z (pivot i) = z := by
  decide +kernel

theorem route (H : Subgroup P) (r : R ∈ H) (s : mate ∈ H) (i : Fin 5) :
    Ready H (pivot i) := by
  intro z hz
  have h : pivot i ≤ pivot (highest z) :=
    (by decide +kernel : ∀ a : Fin 5, ∀ y : I, pivot a ≤ y → pivot a ≤ pivot (highest y)) i z hz
  refine ⟨leap i z,leap_mem H r s i z,?_,leap_at i z hz⟩
  intro x hx
  simp only [leap,Equiv.Perm.mul_apply,shear_lower i (highest z) x hx,
    pieces_lower _ (highest z) x (hx.trans_le h)]

end Linear

end
end ThreeWeight.General.Peer32
