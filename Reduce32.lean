module
public import Sort32
public import Proj32
public import Anchor32
public import Clique32
import Mathlib.Tactic.FinCases

@[expose] public section
namespace ThreeWeight.General.Class32
open Finset Sharp32 Proj32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open Clique32
abbrev Bundle := ℕ × ℕ × ℕ × ℕ × ℕ
def data (q : Fin 20 → Vec) : Bundle :=
  (labels q 0, labels q 1, labels q 2, labels q 3, labels q 4)
def unroll (s : Bundle) : Fin 20 → Vec := fun j =>
  ![tail s.1 j,tail s.2.1 j,tail s.2.2.1 j,tail s.2.2.2.1 j,tail s.2.2.2.2 j]

theorem unroll_data (q : Fin 20 → Vec) : unroll (data q) = q := by
  funext j i
  fin_cases i <;> simp [unroll,data,labels,unpack]

variable {D : Space 32} {e : Frame} {q : Fin 20 → Vec}

theorem make_first (hd : Good D) (a : D) (ha : wt a.val = 12) :
    ∃ f : Frame, Blocks D f ∧ First D f model := by
  obtain ⟨e,hb⟩ := frame hd a ha
  obtain ⟨p,hp⟩ := (stars hd hb).1
  obtain ⟨σ,t,τ,eq⟩ := normalize p (injective_first hd hb hp)
    (rows2 hd hb hp) (rows4 hd hb hp)
  exact ⟨_,hb.move' σ (Equiv.refl _) τ, hp.move' hb _ _ _ _ eq⟩

theorem make_anchor (hd : Good D) (hb : Blocks D e) (hp : First D e model) :
    ∃ (f : Frame) (q : Fin 20 → Vec), Blocks D f ∧ First D f model ∧
        Second D f q ∧ q 19 = 0 ∧ labels q 0 ∈ reps := by
  obtain ⟨q,hq,hz⟩ := (stars hd hb).2
  obtain ⟨σ,t,τ,b,z,hmem,hp',hz'⟩ :=
    anchor _ (mem_rows (valid_one hd hb hp hq hz 0))
  have ht : z < 2^19 := (by decide +kernel : ∀ n ∈ reps, n < 2^19) z hmem
  have hr (j : Fin 20) : q (τ j) 0 + b = tail z j := by
    have hy := hz' j
    change tail (labels q 0) (τ j) + b = tail z j at hy
    rw [labels,unpack] at hy
    exact hy
  have hn : q (τ 19) 0 = b := by
    apply (sumzero _ _).mp
    rw [hr]
    change (if z.testBit 19 then (1:Bit) else 0) = 0
    rw [high_zero ht le_rfl]
    rfl
  obtain ⟨q',hq',hu,heq⟩ := second_reorient hb hq σ τ
  refine ⟨_,q', hb.move' _ _ _, hp.move' hb σ _ τ t hp', hq',hu,?_⟩
  have hh : (fun j => q' j 0) = tail z := by
    funext j
    rw [heq,hn,hr]
  rw [labels,hh,pack_tail (by omega)]
  exact hmem

theorem reduce (hd : Good D) (a : D) (ha : wt a.val = 12) :
    ∃ (s : Bundle) (f : Frame), s ∈ solutions ∧ Blocks D f ∧ First D f model ∧
      Second D f (unroll s) := by
  obtain ⟨e,hb,hp⟩ := make_first hd a ha
  obtain ⟨e',q,hb',hp',hq,hz,hm⟩ := make_anchor hd hb hp
  obtain ⟨f,r,hB,hP,hQ,hZ,he,h₁,h₂,h₃⟩ := sort hd hb' hp' hq hz
  have v := valid_one hd hB hP hQ hZ
  have u := valid_pair hd hB hP hQ hZ
  rw [← he] at hm
  refine ⟨data r,f,?_,hB,hP,by rw [unroll_data]; exact hQ⟩
  exact complete hm h₁ h₂ h₃ (total hd hB hP hQ hZ)
    (v 1) (v 2) (v 3) (v 4)
    (u 0 1 (by decide)) (u 0 2 (by decide)) (u 0 3 (by decide)) (u 0 4 (by decide))
    (u 1 2 (by decide)) (u 1 3 (by decide)) (u 1 4 (by decide))
    (u 2 3 (by decide)) (u 2 4 (by decide)) (u 3 4 (by decide))

end
end ThreeWeight.General.Class32
