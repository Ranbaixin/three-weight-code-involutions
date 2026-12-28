module
public import Odd32Bits

/-! A four-position transversal statistic, computed by deleting or including the last coordinate. -/
@[expose] public section
namespace ThreeWeight.General.Hit32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Odd32 (I idx)

def hits (C : Space 32) (s : Finset I) : Prop :=
  ∀ x : C, wt x.val = 20 → ∃ i ∈ s, x.val i ≠ 0

def transversals (C : Space 32) : ℕ :=
  ((powersetCard 4 (univ : Finset I)).filter (hits C)).card

def covered (m : I → ℕ) (a : ℕ) (s : Finset I) :=
  ∀ t : ℕ, a.testBit t = true → ∃ i ∈ s, (m i).testBit t = false

theorem covered_empty (m : I → ℕ) (a : ℕ) : covered m a ∅ ↔ a = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    cases e : a.testBit j
    · simp
    · obtain ⟨i,hi,_⟩ := h _ e
      exact (notMem_empty i hi).elim
  · rintro rfl i hi
    simp at hi

theorem covered_insert (m : I → ℕ) (a : ℕ) (s : Finset I) (i : I) :
    covered m a (insert i s) ↔ covered m (a &&& m i) s := by
  constructor
  · intro h t ht
    simp only [Nat.testBit_and,Bool.and_eq_true] at ht
    obtain ⟨j,hj,hb⟩ := h t ht.1
    rcases mem_insert.mp hj with rfl|hh
    · simp [ht.2] at hb
    exact ⟨j,hh,hb⟩
  · intro h t ht
    cases e : (m i).testBit t with
    | false => exact ⟨i,mem_insert_self _ _,e⟩
    | true =>
      obtain ⟨j,hj,hb⟩ := h t (by simp [Nat.testBit_and,ht,e])
      exact ⟨j,mem_insert_of_mem hj,hb⟩

/-- The mask tracks all options remaining after the chosen positions. -/
def tally (m : I → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, a => if k = 0 ∧ a = 0 then 1 else 0
  | _ + 1, 0, a => if a = 0 then 1 else 0
  | n + 1, k + 1, a => tally m n (k + 1) a + tally m n k (a &&& m (idx n))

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
    ((powersetCard (k+1) (insert i s)).filter (covered m a)).card =
    ((powersetCard (k+1) s).filter (covered m a)).card +
    ((powersetCard k s).filter (covered m (a &&& m i))).card := by
  rw [powersetCard_succ_insert h,filter_union,filter_image]
  have dis : Disjoint
      ((powersetCard (k+1) s).filter (covered m a))
      (((powersetCard k s).filter fun t => covered m a (insert i t)).image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨r,_,rfl⟩ := mem_image.mp ht'
    exact h ((mem_powersetCard.mp (mem_filter.mp ht).1).1 (mem_insert_self _ _))
  rw [card_union_of_disjoint dis,card_image_of_injOn]
  · simp only [covered_insert]
  · intro u hu v hv he
    have nu : i ∉ u := fun hi => h ((mem_powersetCard.mp (mem_filter.mp hu).1).1 hi)
    have nv : i ∉ v := fun hi => h ((mem_powersetCard.mp (mem_filter.mp hv).1).1 hi)
    simpa [nu,nv] using congrArg (fun t : Finset I => t.erase i) he

theorem tally_eq (m : I → ℕ) (n : ℕ) (hn : n ≤ 32) (k a : ℕ) :
    tally m n k a = ((powersetCard k (positions n)).filter (covered m a)).card := by
  induction n generalizing k a with
  | zero =>
    have h0 : positions 0 = ∅ := by simp [positions]
    rw [h0]
    cases k with
    | zero => by_cases h : a = 0 <;> simp [tally,filter_singleton,covered_empty,h]
    | succ k =>
      rw [show powersetCard (k + 1) (∅ : Finset I) = ∅ from
        powersetCard_eq_empty.mpr (by simp)]
      simp [tally]
  | succ n ih =>
    cases k with
    | zero => by_cases h : a = 0 <;> simp [tally,filter_singleton,covered_empty,h]
    | succ k =>
      obtain ⟨e,he⟩ := idx_law n hn
      rw [e,step m a _ _ he,tally,ih (by omega),ih (by omega)]

theorem tally_full (m : I → ℕ) (C : Space 32)
    (e : ∀ s : Finset I, hits C s ↔ covered m (2^1024-1) s) :
    transversals C = tally m 32 4 (2^1024-1) := by
  have hh : positions 32 = univ := by ext; simp [positions]
  rw [tally_eq m 32 le_rfl,hh,transversals]
  congr 1
  exact filter_congr fun s _ => e s

end
end ThreeWeight.General.Hit32
