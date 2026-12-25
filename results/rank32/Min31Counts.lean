module
public import Min31Moments
import all Universal
import all Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds for ordered pair counts allowing repeated and zero columns. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n : ℕ} (C : Space n)

private theorem twin (a : Form C) : a+a = 0 := by
  exact LinearMap.ext fun x => (by decide : ∀ i : ZMod 2, i+i = 0) (a x)

theorem count_bound (f : Form C) (ne : f ≠ 0) :
    orderedCount C f ≤ 2 * ((PairFibre C f).card : ℤ) := by
  let U := PairFibre C f
  let S := univ.filter fun p : Fin n × Fin n => coord C p.1 + coord C p.2 = f
  have incl : S ⊆ U ∪ U.image Prod.swap := by
    rintro ⟨i,j⟩ h
    have h' : coord C i + coord C j = f := (mem_filter.mp h).2
    rcases lt_trichotomy i j with hj|hj|hj
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hj,h'⟩)
    · subst j
      exact (ne (h'.symm.trans (twin C _))).elim
    · exact mem_union_right _ (mem_image.mpr ⟨(j,i),
        mem_filter.mpr ⟨mem_univ _,hj,(add_comm _ _).trans h'⟩,rfl⟩)
  have sz := (card_le_card incl).trans (card_union_le U _)
  have tail : (U.image Prod.swap).card ≤ U.card := card_image_le
  change (S.card : ℤ) ≤ 2 * (U.card : ℤ)
  omega

theorem equal_bound (f : Form C) :
    n + mult C f * (mult C f - 1) ≤ orderedCount C 0 := by
  let T := univ.filter fun i => coord C i = f
  let Δ (i : Fin n) := (i,i)
  let R := univ \ T
  let S := univ.filter fun p : Fin n × Fin n => coord C p.1 + coord C p.2 = 0
  have dj : Disjoint (T ×ˢ T) (R.image Δ) := by
    rw [disjoint_left]
    intro p h k
    obtain ⟨i,hi,rfl⟩ := mem_image.mp k
    exact (mem_sdiff.mp hi).2 (mem_product.mp h).1
  have incl : (T ×ˢ T) ∪ (R.image Δ) ⊆ S := by
    rintro ⟨i,j⟩ h
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change coord C i + coord C j = 0
    rcases mem_union.mp h with h|h
    · obtain ⟨hi,hj⟩ := mem_product.mp h
      have ei : coord C i = f := (mem_filter.mp hi).2
      have ej : coord C j = f := (mem_filter.mp hj).2
      rw [ei,ej,twin]
    · obtain ⟨r,_,e⟩ := mem_image.mp h
      change (r,r) = (i,j) at e
      cases e
      exact twin C _
  have sz := card_le_card incl
  have nt : T.card ≤ n := by simpa using card_le_univ T
  have z : R.card = n - T.card := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  rw [card_union_of_disjoint dj,card_product,card_image_of_injective,
    z] at sz
  · change n + (T.card : ℤ) * ((T.card : ℤ) - 1) ≤ (S.card : ℤ)
    have s : (T.card : ℤ) * T.card + (n - T.card : ℕ) ≤ S.card := by exact_mod_cast sz
    rw [Nat.cast_sub nt] at s
    linarith
  · exact fun _ _ e => congrArg Prod.fst e


end
end ThreeWeight.General.LowDual
