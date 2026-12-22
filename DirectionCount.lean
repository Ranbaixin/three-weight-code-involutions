module
public import SliceFourier
import all Moments
import Mathlib.Tactic.NormNum

/-! Recover every difference multiplicity of the high-correlation set.
Only separation by binary characters is needed for inversion. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.SmallCubic
open Finset Bias
open scoped Classical
set_option maxHeartbeats 3000000
variable {G : Type} [AddCommGroup G] [Fintype G]

def Separates (G : Type) [AddCommGroup G] :=
  ∀ x : G, x ≠ 0 → ∃ l : Dual G, l x = 1

theorem sep_subgroup (H : AddSubgroup V) : Separates H := by
  intro x ne
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ 0 := by
    by_contra! c
    exact ne (Subtype.ext (funext c))
  refine ⟨(LinearMap.proj i : Frequency).toAddMonoidHom.comp H.subtype,?_⟩
  exact (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hi

section
variable [Fintype (Dual G)]

omit [Fintype G] in
theorem orth_dual (sep : Separates G) (x : G) :
    (∑ l : Dual G, bitSign (l x)) = if x = 0 then (Fintype.card (Dual G) : ℤ) else 0 := by
  by_cases e : x = 0
  · simp [e,bitSign]
  obtain ⟨k,hk⟩ := sep x e
  have eq := Equiv.sum_comp (Equiv.addRight k) (fun l : Dual G => bitSign (l x))
  have neg (l : Dual G) : bitSign ((l+k) x) = -bitSign (l x) := by
    rw [AddMonoidHom.add_apply,hk]
    exact (by decide : ∀ i : ZMod 2, bitSign (i+1) = -bitSign i) _
  change (∑ l : Dual G, bitSign ((l+k) x)) = ∑ l : Dual G, bitSign (l x) at eq
  simp only [neg,sum_neg_distrib] at eq
  rw [ite_eq_right e]
  omega

theorem dual_sum (sep : Separates G) (f : G → ℤ) (x : G) :
    (∑ l : Dual G, ft f l * bitSign (l (-x))) =
      f x * (Fintype.card (Dual G) : ℤ) := by
  have char (l : Dual G) (y : G) :
      bitSign (l y) * bitSign (l (-x)) = bitSign (l (y + -x)) := by
    rw [map_add]; exact (sign_add _ _).symm
  simp only [ft,sum_mul,mul_assoc,char]
  rw [sum_comm]
  simp only [← mul_sum,orth_dual sep,← sub_eq_add_neg,sub_eq_zero,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true]

end

theorem inversion (sep : Separates G) (f k : G → ℤ) (e : ∀ l, ft f l = ft k l) : f = k := by
  let _ : Fintype (Dual G) := Fintype.ofInjective (fun l : Dual G => (l : G → ZMod 2))
    (fun _ _ h => AddMonoidHom.ext (congrFun h))
  have nn : (Fintype.card (Dual G) : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext x
  apply mul_right_cancel₀ nn
  rw [← dual_sum sep,← dual_sum sep]
  simp_rw [e]

variable {f : G → ℤ} (h : SmallCubic f)
include h

theorem mark_square (l : Dual G) :
    ft (ac (mark f)) l =
      ft (fun x => (if x = 0 then 12 else 0) + 4 * mark f x + 2) l := by
  rw [← sq_ft]
  have eq : ft (fun x => (if x = 0 then 12 else 0) + 4 * mark f x + 2) l =
      12 + 4 * ft (mark f) l + 2 * (if l = 0 then (Fintype.card G : ℤ) else 0) := by
    simp only [ft,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,
      ite_true,map_zero,show bitSign 0 = 1 by rfl,mul_one,mul_assoc,← mul_sum,orth]
  rw [eq]
  by_cases ne : l = 0
  · subst l
    norm_num [ft,bitSign,h.volume,h.size]
  rw [ite_eq_right ne]
  rcases (h.direction_values ne).2 with a|a <;> rw [a] <;> decide

theorem intersections (sep : Separates G) (u : G) (ne : u ≠ 0) :
    ((dirs f).filter fun v => v+u ∈ dirs f).card = if u ∈ dirs f then 6 else 2 := by
  have e := congrFun (inversion sep _ _ h.mark_square) u
  have t (x : G) : mark f x = if x ∈ dirs f then 1 else 0 := by simp [mark,dirs]
  have a : ac (mark f) u = ((dirs f).filter fun v => v+u ∈ dirs f).card := by
    simp only [ac,diff,t,ite_mul,one_mul,zero_mul,← sum_filter]
    simp
  rw [a,t,ite_eq_right ne] at e
  split_ifs at * <;> omega

end ThreeWeight.Unrestricted.SmallCubic
