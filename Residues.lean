module

public import RowKernel
import all Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Each witness is a sum of two-coordinate tests on three remaining tags.
A single pair of coordinate tests leaves at least four dimensions free.
Splits enumerate *all* tails of one row, in lookup order. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Check
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

abbrev AxisId := Fin 7
abbrev Atom := AxisId × AxisId
abbrev Weight := List Atom

def flag (i : AxisId) (z : Ix) : ℤ :=
  if i.val = 6 ∨ z.val.testBit i.val then 1 else 0

def coord (i : AxisId) : Point :=
  if h : i.val < 6 then LinearMap.proj ⟨i.val,h⟩ else 0
def phase (i : AxisId) : ℤ := if i.val = 6 then -1 else 1

private theorem flag_eq (i : AxisId) (z : Ix) :
    2 * flag i z = 1 - phase i * bitSign (coord i (vec z)) := by
  revert i z
  decide +kernel

private theorem div64 (v : Point) : 64 ∣ ∑ z : Ix, bitSign (v (vec z)) := by
  rw [show (∑ z : Ix, bitSign (v (vec z))) = ∑ x : K, bitSign (v x) from
    Equiv.sum_comp enumK (fun x => bitSign (v x))]
  change 64 ∣ ∑ x : K, sign (v.toAddMonoidHom x)
  rw [orthogonal]
  split
  · rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]; decide
  exact dvd_zero _

def chargeAt (w : Weight) (z : Ix) : ℤ :=
  (w.map fun ij => flag ij.1 z * flag ij.2 z).sum

private theorem atom_div (v : Point) (i j : AxisId) :
    16 ∣ ∑ z : Ix, flag i z * flag j z * bitSign (v (vec z)) := by
  have eq (z : Ix) : 4 * (flag i z * flag j z * bitSign (v (vec z))) =
      bitSign (v (vec z)) - phase i * bitSign ((v + coord i) (vec z)) -
        phase j * bitSign ((v + coord j) (vec z)) +
        (phase i * phase j) * bitSign ((v + coord i + coord j) (vec z)) := by
    have h (f g : Point) : bitSign ((f + g) (vec z)) =
        bitSign (f (vec z)) * bitSign (g (vec z)) := sign_add _ _
    rw [h (v + coord i),h v,h v,show 4 * (flag i z * flag j z * bitSign (v (vec z))) =
      (2 * flag i z) * (2 * flag j z) * bitSign (v (vec z)) by ring,flag_eq,flag_eq]
    ring
  have k : 64 ∣ 4 * ∑ z : Ix, flag i z * flag j z * bitSign (v (vec z)) := by
    rw [mul_sum]
    simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum]
    exact dvd_add (dvd_sub (dvd_sub (div64 v) (dvd_mul_of_dvd_right (div64 _) _))
      (dvd_mul_of_dvd_right (div64 _) _)) (dvd_mul_of_dvd_right (div64 _) _)
  omega

theorem weight_div (D : Generator) (b : Tag) (w : Weight) :
    16 ∣ ∑ z : Ix, chargeAt w z * rows D 0 (vec z) b := by
  induction w with
  | nil => simp [chargeAt]
  | cons ij w ih =>
    simp only [chargeAt,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
    apply dvd_add _ ih
    unfold rows layer
    simp only [mul_sum]
    rw [sum_comm]
    apply dvd_sum
    intro i _
    by_cases h : tagged D high (0+b) i
    · simp only [h,ite_true]
      exact atom_div (pt D i) ij.1 ij.2
    simp only [h,ite_false,mul_zero,sum_const_zero,dvd_zero]

structure Witness where
  x : Weight
  y : Weight
  z : Weight
  deriving Repr

def val (w : Witness) (z : Ix) (r : Q) : ℤ :=
  chargeAt w.x z * r.a + chargeAt w.y z * r.b + chargeAt w.z z * r.c

theorem total_div (D : Generator) (w : Witness) :
    16 ∣ ∑ z : Ix, val w z (rest (rows D 0 (vec z))) := by
  simp only [val,rest,sum_add_distrib]
  exact dvd_add (dvd_add (weight_div D _ _) (weight_div D _ _)) (weight_div D _ _)

abbrev Table := Ix → List Q
abbrev Fits (D : Generator) (T : Table) :=
  ∀ z : Ix, rest (rows D 0 (vec z)) ∈ T z

def localValue (w : Witness) (z : Ix) : List Q → ℤ
  | [] => 0
  | x :: _ => val w z x

/-- Sum in the same order as the finite type, without reducing a Finset. -/
def foldZ (f : Ix → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => if h : n < 64 then foldZ f n + f ⟨n,h⟩ else 0

private theorem sum64 (f : Ix → ℤ) : (∑ z, f z) = foldZ f 64 := by
  let g (i : ℕ) := if h : i < 64 then f ⟨i,h⟩ else 0
  have gen (n : ℕ) (hn : n ≤ 64) : (∑ i ∈ range n, g i) = foldZ f n := by
    induction n with
    | zero => simp [foldZ]
    | succ n ih =>
      rw [sum_range_succ,ih (by omega),foldZ,dite_eq_left (show n < 64 by omega)]
      simp [g,show n < 64 by omega]
  rw [← gen 64 le_rfl,← Fin.sum_univ_eq_sum_range]
  simp [g]

def leaf (T : Table) (w : Witness) : Bool :=
  (List.finRange 64).all (fun z => (T z).all fun r =>
    decide (16 ∣ val w z r - localValue w z (T z))) &&
  decide (¬ 16 ∣ foldZ (fun z => localValue w z (T z)) 64)

theorem leaf_sound {D : Generator} {T : Table} (fits : Fits D T) {w : Witness}
    (ok : leaf T w = true) : False := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have h : 16 ∣ ∑ z : Ix, (val w z (rest (rows D 0 (vec z))) - localValue w z (T z)) :=
    dvd_sum fun z _ => of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp a _ (List.mem_finRange z)) _ (fits z))
  rw [sum_sub_distrib] at h
  have k := dvd_sub (total_div D w) h
  rw [sub_sub_cancel,sum64] at k
  exact (of_decide_eq_true b) k

/-- At a split the child list must have exactly one child per remaining row. -/
inductive Tree where
  | done (w : Witness)
  | fork (z : Ix) (children : List Tree)

def check : ℕ → Table → Tree → Bool
  | 0, _, _ => false
  | _+1, T, .done w => leaf T w
  | n+1, T, .fork z cs =>
    decide ((T z).length = cs.length) &&
    ((T z).zip cs).all (fun rc => check n (fun y => if y = z then [rc.1] else T y) rc.2)

theorem check_sound (n : ℕ) {D : Generator} {T : Table} (fits : Fits D T) {t : Tree}
    (ok : check n T t = true) : False := by
  induction n generalizing T t with
  | zero => contradiction
  | succ n ih =>
    cases t with
    | done w => exact leaf_sound fits ok
    | fork z cs =>
      obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
      have len' : (T z).length = cs.length := of_decide_eq_true len
      have mem : rest (rows D 0 (vec z)) ∈ ((T z).zip cs).map Prod.fst := by
        rw [List.map_fst_zip len'.le]
        exact fits z
      obtain ⟨⟨x,sub⟩,hx,rfl'⟩ := List.mem_map.mp mem
      have cert := List.all_eq_true.mp all _ hx
      apply ih _ cert
      intro y
      by_cases e : y = z
      · subst y
        simp only [ite_true,List.mem_singleton]
        exact rfl'.symm
      simp only [e,ite_false]
      exact fits y

end ThreeWeight.Unrestricted.Joint.Check
