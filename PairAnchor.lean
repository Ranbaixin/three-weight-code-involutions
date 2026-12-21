module

public import BlockMoves
public import GridMatch
import Mathlib.Tactic.FinCases

/-! For the size-two zero layer, three local comparisons suffice. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Anchor
open Finset Grid
open scoped Classical

abbrev Word := Fin 64

def word (x : K) : Point where
  toFun z := ∑ j, z j * x j
  map_add' z y := by simp [add_mul,sum_add_distrib]
  map_smul' c z := by simp [mul_sum,mul_assoc]

def ptOf (n : Word) := word (digit n)

def value (v : Point) : ℕ :=
  (v (unit 0)).val + 2*(v (unit 1)).val + 4*(v (unit 2)).val +
    8*(v (unit 3)).val + 16*(v (unit 4)).val + 32*(v (unit 5)).val

theorem word_unit (x : K) (j : Fin 6) : word x (unit j) = x j := by
  simp [word,unit]

theorem value_pt (n : Word) : value (ptOf n) = n.val := by
  unfold value ptOf
  simp only [word_unit]
  revert n
  decide +kernel

theorem onto_pt (v : Point) : ∃ n, ptOf n = v := by
  obtain ⟨n,h⟩ := digit_bijective.2 (fun j => v (unit j))
  refine ⟨n,?_⟩
  apply LinearMap.ext
  intro z
  have spread : z = ∑ j, z j • unit j := by
    funext k
    simp [Finset.sum_apply,unit,Pi.smul_apply]
  rw [ptOf,h]
  conv_rhs => rw [spread]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

def rank (P : Prefix) : ℕ := ∑ v ∈ P 0, value v
def moved (a : Fin 3) (v : Point) := v.comp (Sym.changeBlock a).E.toLinearMap

theorem moved_inj (a : Fin 3) : Function.Injective (moved a) := by
  intro x y h
  apply LinearMap.ext
  intro z
  have u := DFunLike.congr_fun h ((Sym.changeBlock a).E.symm z)
  simpa [moved] using u

theorem origin_eq (P : Prefix) (a : Fin 3) :
    (Sym.changeBlock a).act 0 P 0 = (P 0).image (moved a) := by
  have z : (Sym.changeBlock a).back 0 = 0 := by ext; simp [Sym.back]
  rw [Sym.act,z]
  apply image_congr
  intro v _
  apply LinearMap.ext
  intro t
  simp [Sym.move,Sym.delta,moved,z]

theorem lower {P : Prefix} {v : Point} (ne : v ≠ 0) (eq : P 0 = {0,v})
    (mn : ∀ (g : Sym) (a : Point), a ∈ P 0 → rank P ≤ rank (g.act a P)) (j : Fin 3) :
    value v ≤ value (moved j v) := by
  have m := mn (Sym.changeBlock j) 0 (by simp [eq])
  rw [rank,rank,origin_eq,sum_image (moved_inj j).injOn,eq] at m
  have u : moved j 0 = 0 := rfl
  simpa [Ne.symm ne,u] using m

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem tiny (n : Word) (a : bitSign (ptOf n (diag 1)) = -1)
    (b : bitSign (ptOf n (diag 2)) = -1)
    (le : ∀ j, n.val ≤ value (moved j (ptOf n))) :
    n = 3 ∨ n = 6 ∨ n = 23 ∨ n = 63 := by
  revert n
  decide +kernel

theorem four_anchors {P : Prefix} (c : Candidate (-1) P)
    (mn : ∀ (g : Sym) (a : Point), a ∈ P 0 → rank P ≤ rank (g.act a P)) :
    ∃ n : Word, (n = 3 ∨ n = 6 ∨ n = 23 ∨ n = 63) ∧ P 0 = {0,ptOf n} := by
  have h := c.number 0 (.inl rfl)
  change ((P 0).card : ℤ) = 2 at h
  have hs : ((P 0).erase 0).card = 1 := by rw [card_erase_of_mem c.origin]; omega
  obtain ⟨v,hv⟩ := card_eq_one.mp hs
  have ne : v ≠ 0 := (mem_erase.mp (show v ∈ (P 0).erase 0 by simp [hv])).1
  have eq : P 0 = {0,v} := by
    calc P 0 = insert 0 ((P 0).erase 0) := (insert_erase c.origin).symm
         _ = _ := by rw [hv]
  obtain ⟨n,rfl⟩ := onto_pt v
  have b (x : J) (hx : x = 1 ∨ x = 2) : bitSign (ptOf n (diag x)) = -1 := by
    have t := balance c 0 (.inl rfl) _ hx
    simp only [coeff,eq,sum_insert (show (0 : Point) ∉ ({ptOf n} : Finset Point) by
      simp [Ne.symm ne]),sum_singleton,LinearMap.zero_apply,show bitSign 0 = 1 by rfl] at t
    omega
  refine ⟨n,tiny n (b _ (.inl rfl)) (b _ (.inr rfl)) ?_,eq⟩
  intro j
  rw [← value_pt n]
  exact lower ne eq mn j

end ThreeWeight.Unrestricted.Joint.Anchor
