module
public import DualMacWilliams
public import Mathlib.Data.Finset.SymmDiff
import all DualMacWilliams
import all Moments

/-! A localized binary MacWilliams identity, with a prescribed coordinate subset.
At the first possible nonzero dual weight it gives the number of supports
containing that subset. No design or group-action assumption is used. -/
@[expose] public section
namespace ThreeWeight.General.BinaryDual
open Finset
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

/-- Each block is an actual dual support of size d containing T. -/
def blocksThrough (C : Space n) (d : ℕ) (T : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (univ.powersetCard d).filter fun S => T ⊆ S ∧ checks C S

/-- A fixed translate of the dual code written in support coordinates. -/
def translateAt (C : Space n) (T : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (univ.powersetCard k).filter fun U => checks C (T ∆ U)

def character (T : Finset (Fin n)) (w : Fin n → ZMod 2) : ℤ :=
  if ∑ i ∈ T, w i = 0 then 1 else -1

theorem mem_blocksThrough (C : Space n) (d : ℕ) (T S : Finset (Fin n)) :
    S ∈ blocksThrough C d T ↔ S.card = d ∧ T ⊆ S ∧ checks C S := by
  rw [blocksThrough,mem_filter,mem_powersetCard_univ]

theorem mem_translateAt (C : Space n) (T U : Finset (Fin n)) (k : ℕ) :
    U ∈ translateAt C T k ↔ U.card = k ∧ checks C (T ∆ U) := by
  rw [translateAt,mem_filter,mem_powersetCard_univ]

private theorem sum_xor (T U : Finset (Fin n)) (w : Fin n → ZMod 2) :
    (∑ i ∈ T ∆ U, w i) = (∑ i ∈ T, w i) + (∑ i ∈ U, w i) := by
  have sum_as_dot (A : Finset (Fin n)) : (∑ i ∈ A, w i) = ∑ i, binaryWord A i * w i := by
    simp only [binaryWord,ite_mul,one_mul,zero_mul,← sum_filter]
    simp
  have bit (i : Fin n) : binaryWord (T ∆ U) i = binaryWord T i + binaryWord U i := by
    by_cases a : i ∈ T <;> by_cases b : i ∈ U <;>
      simp [binaryWord,mem_symmDiff,a,b]
    decide
  rw [sum_as_dot (T ∆ U),sum_as_dot T,sum_as_dot U]
  simp only [bit,add_mul,sum_add_distrib]

/-- Fourier counting of all dual translates, by every possible weight. -/
theorem local_macWilliams (C : Space n) [Fintype C] (T : Finset (Fin n)) (k : ℕ) :
    (∑ x : C, character T x.val * kraw n (wt x.val) k) =
      (2 : ℤ)^Module.finrank (ZMod 2) C * (translateAt C T k).card := by
  have column (U : Finset (Fin n)) :
      (∑ x : C, character T x.val * sign (∑ i ∈ U, x.val i)) =
        if checks C (T ∆ U) then (Fintype.card C : ℤ) else 0 := by
    let f : C →+ ZMod 2 :=
      { toFun := fun x => ∑ i ∈ T ∆ U, x.val i
        map_zero' := by simp
        map_add' := fun x y => by simp [sum_add_distrib] }
    have row (x : C) : character T x.val * sign (∑ i ∈ U, x.val i) = sign (f x) := by
      change sign (∑ i ∈ T, x.val i) * sign (∑ i ∈ U, x.val i) =
        sign (∑ i ∈ T ∆ U, x.val i)
      rw [sum_xor,sign_add]
    simp only [row]
    refine (orthogonal f).trans ?_
    exact if_congr Iff.rfl rfl rfl
  simp_rw [← sign_sum,mul_sum]
  rw [sum_comm]
  simp only [column,← sum_filter,sum_const,nsmul_eq_mul,translateAt]
  rw [mul_comm,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,Nat.cast_pow,Nat.cast_ofNat]

theorem check_bound (C : Space n) (d : ℕ) (hd : ∀ x : dual C, x ≠ 0 → d ≤ wt x.val)
    (S : Finset (Fin n)) (hs : checks C S) (hne : S ≠ ∅) : d ≤ S.card := by
  let v : dual C := ⟨binaryWord S,(word_mem_iff C S).mpr hs⟩
  have e : wt v.val = S.card := congrArg Finset.card (word_support S)
  have hv : v ≠ 0 := by
    intro h
    rw [h] at e
    exact hne (card_eq_zero.mp (by simpa [wt] using e.symm))
  exact (hd v hv).trans_eq e

/-- Under the packing bound, any completion other than U = T is disjoint
from T and gives a minimum dual word. The diagonal U = T is counted once. -/
theorem translate_boundary (C : Space n) (d : ℕ) (hd : ∀ x : dual C, x ≠ 0 → d ≤ wt x.val)
    (hd0 : 0 < d) (T : Finset (Fin n)) (k : ℕ) (h : T.card + k ≤ d) :
    (translateAt C T k).card = (if T.card = k then 1 else 0) +
      (if T.card + k = d then (blocksThrough C d T).card else 0) := by
  let A := translateAt C T k
  have diagonal : T ∈ A ↔ T.card = k := by
    rw [show A = translateAt C T k from rfl,mem_translateAt]
    simp [checks]
  have total : A.card = (if T.card = k then 1 else 0) + (A.erase T).card := by
    by_cases ht : T.card = k
    · rw [ite_eq_left ht,add_comm,card_erase_add_one (diagonal.mpr ht)]
    · rw [ite_eq_right ht,erase_eq_of_notMem (mt diagonal.mp ht),zero_add]
  have forward (U : Finset (Fin n)) (hU : U ∈ A.erase T) :
      T.card + k = d ∧ T ∆ U ∈ blocksThrough C d T := by
    obtain ⟨hne,hu⟩ := mem_erase.mp hU
    obtain ⟨nu,check⟩ := (mem_translateAt C T U k).mp hu
    have low := check_bound C d hd _ check (mt symmDiff_eq_empty.mp (Ne.symm hne))
    have mid : (T ∆ U).card ≤ (T ∪ U).card := card_le_card symmDiff_subset_union
    have high := card_union_le T U
    have dis : Disjoint T U := card_union_eq_card_add_card.mp (by omega)
    exact ⟨by omega,(mem_blocksThrough C d T _).mpr
      ⟨by omega,by rw [Finset.symmDiff_eq_union dis]; exact subset_union_left,check⟩⟩
  rw [total]
  apply congrArg (fun x : ℕ => (if T.card = k then 1 else 0) + x)
  split
  next eq =>
    refine card_bij' (fun U _ => T ∆ U) (fun S _ => T ∆ S) (fun U hu => (forward U hu).2)
      ?_ (fun U _ => symmDiff_symmDiff_cancel_left T U)
      (fun S _ => symmDiff_symmDiff_cancel_left T S)
    intro S hs
    obtain ⟨ns,sub,check⟩ := (mem_blocksThrough C d T S).mp hs
    refine mem_erase.mpr ⟨?_,(mem_translateAt C T _ k).mpr ⟨?_,?_⟩⟩
    · intro he
      have ze : S = ∅ := by
        rw [← symmDiff_symmDiff_cancel_left T S,he]
        exact symmDiff_eq_empty.mpr rfl
      rw [ze,card_empty] at ns
      omega
    · rw [symmDiff_of_le (show T ≤ S from sub),card_sdiff_of_subset sub,ns]
      omega
    · rw [symmDiff_symmDiff_cancel_left]
      exact check
  next ne =>
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun U hu => ne (forward U hu).1))

theorem local_incidence (C : Space n) [Fintype C] (d : ℕ)
    (hd : ∀ x : dual C, x ≠ 0 → d ≤ wt x.val) (hd0 : 0 < d)
    (T : Finset (Fin n)) (k : ℕ) (h : T.card + k ≤ d) :
    (∑ x : C, character T x.val * kraw n (wt x.val) k) =
      (2 : ℤ)^Module.finrank (ZMod 2) C *
        ((if T.card = k then 1 else 0) +
          (if T.card + k = d then ((blocksThrough C d T).card : ℤ) else 0)) := by
  rw [local_macWilliams,translate_boundary C d hd hd0 T k h]
  simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

end
end ThreeWeight.General.BinaryDual
