module
public import Rebuild32Two
public import Rebuild32Q2Bits

/-! Deletion and inclusion of the last coordinate count every four-set once. -/
@[expose] public section
namespace ThreeWeight.General.Rebuild32.Q2
open Finset Sep32 Sharp32 Mass32
open Odd32 (I idx)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192


theorem two_iff (x : ℕ) : two x = true ↔ ExactlyTwo (fun j => x.testBit j = true) := by
  simpa [two] using drop_twice x

def matchesTwo (m : I → ℕ) (a : ℕ) (s : Finset I) :=
  ExactlyTwo (fun j => a.testBit j = true ∧ ∀ i ∈ s, (m i).testBit j = true)

theorem empty_match (m : I → ℕ) (a : ℕ) : matchesTwo m a ∅ ↔ two a = true := by
  simp [matchesTwo,two_iff]

theorem insert_match (m : I → ℕ) (a : ℕ) (s : Finset I) (i : I) :
    matchesTwo m a (insert i s) ↔ matchesTwo m (a &&& m i) s := by
  simp only [matchesTwo,forall_mem_insert,Nat.testBit_and,Bool.and_eq_true,and_assoc]

def positions (n : ℕ) := (univ : Finset I).filter (fun i => i.val < n)

private theorem idx_law (n : ℕ) (h : n < 32) :
    positions (n + 1) = insert (idx n) (positions n) ∧ idx n ∉ positions n := by
  constructor
  · ext i
    simp only [positions,mem_filter,mem_univ,true_and,mem_insert,idx,Fin.ext_iff,
      Nat.mod_eq_of_lt h]
    omega
  · simp [positions,idx,Nat.mod_eq_of_lt h]

private theorem step (m : I → ℕ) (a : ℕ) (s : Finset I) (i : I) (h : i ∉ s) (k : ℕ) :
    ((powersetCard (k+1) (insert i s)).filter (matchesTwo m a)).card =
    ((powersetCard (k+1) s).filter (matchesTwo m a)).card +
    ((powersetCard k s).filter (matchesTwo m (a &&& m i))).card := by
  rw [powersetCard_succ_insert h,filter_union,filter_image]
  have dis : Disjoint
      ((powersetCard (k+1) s).filter (matchesTwo m a))
      (((powersetCard k s).filter fun t => matchesTwo m a (insert i t)).image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨r,_,rfl⟩ := mem_image.mp ht'
    exact h ((mem_powersetCard.mp (mem_filter.mp ht).1).1 (mem_insert_self _ _))
  rw [card_union_of_disjoint dis,card_image_of_injOn]
  · simp only [insert_match]
  · intro u hu v hv he
    have nu : i ∉ u := fun hi => h ((mem_powersetCard.mp (mem_filter.mp hu).1).1 hi)
    have nv : i ∉ v := fun hi => h ((mem_powersetCard.mp (mem_filter.mp hv).1).1 hi)
    simpa [nu,nv] using congrArg (fun t : Finset I => t.erase i) he

theorem tally_eq (m : I → ℕ) (n : ℕ) (hn : n ≤ 32) (k a : ℕ) :
    tally m n k a = ((powersetCard k (positions n)).filter (matchesTwo m a)).card := by
  induction n generalizing k a with
  | zero =>
    have h0 : positions 0 = ∅ := by simp [positions]
    rw [h0]
    cases k with
    | zero => by_cases h : two a = true <;> simp [tally,filter_singleton,empty_match,h]
    | succ k =>
      rw [show powersetCard (k + 1) (∅ : Finset I) = ∅ from
        powersetCard_eq_empty.mpr (by simp)]
      simp [tally]
  | succ n ih =>
    cases k with
    | zero => by_cases h : two a = true <;> simp [tally,filter_singleton,empty_match,h]
    | succ k =>
      obtain ⟨e,he⟩ := idx_law n hn
      rw [e,step m a _ _ he,tally,ih (by omega),ih (by omega)]


end
end ThreeWeight.General.Rebuild32.Q2
