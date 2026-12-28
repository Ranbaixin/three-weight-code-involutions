module
public import Odd32Frame
import all Aut32Moves

/-! Small checkers for the supplement, rotation, translation and four-coordinate identities. -/
@[expose] public section
namespace ThreeWeight.General.Odd32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def translate :  P where
  toFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30]
  invFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

namespace Tables
variable {f : Tables} {D : Space 32}

def five (i : I) (p q r s t : ℕ) :=
  (if i.val.testBit 0 then p else 0) ^^^
  (if i.val.testBit 1 then q else 0) ^^^
  (if i.val.testBit 2 then r else 0) ^^^
  (if i.val.testBit 3 then s else 0) ^^^
  (if i.val.testBit 4 then t else 0)

theorem in_table {z : ℕ}
    (gen : ∀ i : I, load z i = five i (load z 1) (load z 2) (load z 4) (load z 8) (load z 16))
    (p : digits (load z 1) ∈ D) (q : digits (load z 2) ∈ D)
    (r : digits (load z 4) ∈ D) (s : digits (load z 8) ∈ D)
    (t : digits (load z 16) ∈ D) (i : I) : digits (load z i) ∈ D := by
  have part (x n : ℕ) (hx : digits x ∈ D) :
      digits (if i.val.testBit n then x else 0) ∈ D := by
    split
    · exact hx
    · rw [show digits 0 = 0 from funext (by decide +kernel)]
      exact D.zero_mem
  rw [gen i]
  simp only [five,xor_add]
  exact D.add_mem (D.add_mem (D.add_mem (D.add_mem (part _ _ p) (part _ _ q))
    (part _ _ r)) (part _ _ s)) (part _ _ t)

theorem in_code (d0 : ones ∈ D) (l : ∀ i, digits (load f.L i) ∈ D)
    (q : ∀ i, digits (load f.Q i) ∈ D) (k : ℕ) : digits (f.code k) ∈ D := by
  rw [code,xor_add,xor_add]
  refine D.add_mem (D.add_mem ?_ (l _)) (q _)
  split
  · rw [show digits 0 = 0 from funext (by decide +kernel)]
    exact D.zero_mem
  · rw [show digits 4294967295 = ones from funext (by decide +kernel)]
    exact d0

def len (r : ℕ) (i : I) := load r i

theorem visit {a n : ℕ} (h : ∀ i : I, (step a)^[len n i] i = idx (min 1 i.val)) :
    ∀ i : I, ∃ m : ℕ, ∃ j : Fin 2, (step a)^[m] i = idx j.val :=
  fun i => ⟨len n i,⟨min 1 i.val,by omega⟩,h i⟩

abbrev checks_shift (f : Tables) (z ans : ℕ) :=
  ∀ i j : I, (load z i).testBit (translate j).val = (f.unpack (load ans i)).testBit j.val

theorem shift_part (h : f.Data D) {z ans : ℕ} (ok : f.checks_shift z ans) (i : I) :
    f.frame D (pull translate (digits (load z i))) := by
  have he : pull translate (digits (load z i)) = digits (f.unpack (load ans i)) := by
    funext j
    change digits _ (translate j) = _
    simp only [digits,ok]
  rw [he]
  exact unpack_mem h _

abbrev tetrads (f : Tables) (quad : ℕ) :=
  ∀ j : I, (1 <<< j.val) ^^^ (2 ^^^ 1) ^^^ (1 <<< (join j 1).val) =
    f.unpack (load quad j)

theorem tetrads_mem (h : f.Data D) {quad : ℕ} (hquad : f.tetrads quad) :
    ∀ j : I, ∃ k : I, f.frame D (unit j + (unit 1 + unit 0) + unit k) := by
  intro j
  refine ⟨join j 1,?_⟩
  have hm := unpack_mem h (load quad j)
  rw [← hquad j,xor_add,xor_add,xor_add] at hm
  exact hm

theorem certificate (h : f.Data D) (hd : D = D3 ∨ D = D5) (m : f.Motion)
    {qa qb qc quad : ℕ} (sa : f.checks_shift f.A qa)
    (sb : f.checks_shift f.B qb) (sc : f.checks_shift f.C qc)
    (hquad : f.tetrads quad) {w : Fin 2 → I → ℕ} (hw : f.checks w) :
    OddBound D := by
  have ir : R ∈ isometries D := by
    rcases hd with rfl|rfl
    · exact stable3
    · exact stable5
  have it : translate ∈ isometries D := by
    have et : translate = Group32.T := by
      apply Equiv.ext
      decide +kernel
    rw [et]
    exact Group32.shift D hd
  have ht : Stable (f.frame D) translate := by
    apply stable_by h it
    rintro z (rfl|rfl|rfl)
    · exact shift_part h sa
    · exact shift_part h sb
    · exact shift_part h sc
  exact odd_of_frame (contains_D h D.zero_mem) (frame_add h) (rotation_stable ir m)
    ht rfl ir it (tetrads_mem h hquad) (reduced h ir m hw)

end Tables

end
end ThreeWeight.General.Odd32
