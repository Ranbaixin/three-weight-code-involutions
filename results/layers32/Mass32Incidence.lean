module
public import Mass32Rooted

/-! Counts of weight-six representatives with a marked first error.
For an error E of weight six, additional representatives correspond
bijectively to weight-twelve words containing E. Two such words have a
common error support exactly when they coincide or intersect in six places. -/
@[expose] public section
namespace ThreeWeight.General.Mass32
open Finset
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def blocks (D : Space 32) : Finset D :=
  letI : Fintype D := Fintype.ofFinite _
  univ.filter fun a : D => wt a.val = 12

def through (D : Space 32) (y : Vec32) : Finset D :=
  (blocks D).filter fun a => supp y ⊆ supp a.val

theorem mem_blocks {D : Space 32} {a : D} : a ∈ blocks D ↔ wt a.val = 12 := by
  simp [blocks]

theorem blocks_card (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) : (blocks D).card = 496 :=
  (Sharp32.extended_spectrum D (Parent32.forced D hd hk) hk).2.1

theorem other_neighbours (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (y : Vec32) (hy : wt y = 6) : (near D y 6).erase 0 = through D y := by
  ext a
  rw [mem_erase,mem_near,through,mem_filter,mem_blocks]
  have e := weight_identity y a.val
  rw [add_comm y a.val] at e
  have bound : (supp y ∩ supp a.val).card ≤ wt y := card_le_card inter_subset_left
  constructor
  · rintro ⟨ne,h⟩
    have low := hd a ne
    refine ⟨by omega,inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left ?_)⟩
    change wt y ≤ _
    omega
  · rintro ⟨ha,sub⟩
    rw [inter_eq_left.mpr sub] at e
    change wt y + wt a.val = wt (a.val + y) + 2 * wt y at e
    refine ⟨?_,by omega⟩
    intro h
    subst a
    simp [wt] at ha

theorem other_count (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (y : Vec32) (hy : y ∈ words 6) :
    (near D y 6).card - 1 = (through D y).card := by
  have h := mem_words.mp hy
  have hz : (0 : D) ∈ near D y 6 := mem_near.mpr (by simpa using h)
  rw [← other_neighbours D hd y h,card_erase_of_mem hz]

theorem first_through (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    (∑ y ∈ words 6, (through D y).card) = 496 * 924 := by
  have row (a : D) (ha : a ∈ blocks D) :
      (∑ y ∈ words 6, if supp y ⊆ supp a.val then 1 else 0) = 924 := by
    have e : (supp a.val).card = 12 := mem_blocks.mp ha
    rw [← card_filter,contained,e]
    decide
  unfold through
  simp only [card_filter]
  rw [sum_comm,sum_eq_card_nsmul row,blocks_card D hd hk]
  decide

private theorem square (D : Space 32) (y : Vec32) :
    (through D y).card ^ 2 =
      ∑ a ∈ blocks D, ∑ b ∈ blocks D, if supp y ⊆ supp a.val ∩ supp b.val then 1 else 0 := by
  unfold through
  rw [sq,card_filter,sum_mul]
  refine sum_congr rfl ?_
  intro a _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro b _
  by_cases ha : supp y ⊆ supp a.val <;> simp [subset_inter_iff,ha]

theorem common_sixes (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (a b : D) (ha : a ∈ blocks D) (hb : b ∈ blocks D) :
    (supp a.val ∩ supp b.val).card.choose 6 =
      (if b = a then 924 else 0) + (if (supp a.val ∩ supp b.val).card = 6 then 1 else 0) := by
  have na : (supp a.val).card = 12 := mem_blocks.mp ha
  by_cases eq : b = a
  · subst b
    rw [inter_self,na,ite_eq_left rfl]
    decide
  rw [ite_eq_right eq,zero_add]
  have e := weight_identity a.val b.val
  rw [mem_blocks.mp ha,mem_blocks.mp hb] at e
  have low := apart hd (Ne.symm eq)
  split
  next h => rw [h,Nat.choose_self]
  next h => exact Nat.choose_eq_zero_of_lt (by omega)

private theorem count_intersections (D : Space 32) (hint : Intersections D)
    (a : D) (ha : a ∈ blocks D) :
    ((blocks D).filter fun b => (supp a.val ∩ supp b.val).card = 6).card = 180 := by
  let : Fintype D := Fintype.ofFinite _
  have e := hint a (mem_blocks.mp ha)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at e
  unfold blocks
  rw [filter_filter]
  exact e

private theorem column_square (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hint : Intersections D) (a : D) (ha : a ∈ blocks D) :
    (∑ y ∈ words 6, ∑ b ∈ blocks D, if supp y ⊆ supp a.val ∩ supp b.val then 1 else 0) =
      924 + 180 := by
  rw [sum_comm]
  have row (b : D) (hb : b ∈ blocks D) :
      (∑ y ∈ words 6, if supp y ⊆ supp a.val ∩ supp b.val then 1 else 0) =
        (if b = a then 924 else 0) +
        (if (supp a.val ∩ supp b.val).card = 6 then 1 else 0) := by
    rw [← card_filter,contained,common_sixes D hd a b ha hb]
  rw [sum_congr rfl row,sum_add_distrib,sum_ite_eq',ite_eq_left ha,← card_filter,
    count_intersections D hint a ha]

theorem second_through (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hint : Intersections D) :
    (∑ y ∈ words 6, (through D y).card ^ 2) = 496 * (924 + 180) := by
  simp only [square]
  rw [sum_comm,sum_eq_card_nsmul (column_square D hd hint),blocks_card D hd hk]
  decide

end
end ThreeWeight.General.Mass32
