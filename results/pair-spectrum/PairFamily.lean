module
public import Universal
import all Moments
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace ThreeWeight.General.Pairs
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}
abbrev Label (C : Space n) := C →+ ZMod 2
variable (C : Space n)
private def F (x : C) : ℤ := ∑ i, sign (x.val i)
private theorem F_eq (x : C) : F C x = n - 2 * (wt x.val : ℤ) := by
  have bit (i : Fin n) : sign (x.val i) = 1 - (if x.val i ≠ 0 then 2 else 0 : ℤ) := by
    by_cases h : x.val i = 0 <;> simp [sign,h]
  simp only [F, bit, sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin, wt]
  ring


def col (i : Fin n) : Label C := ⟨⟨fun x => x.val i, rfl⟩,fun _ _ => rfl⟩
def count (l : Label C) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ col C i + col C j = l then 1 else 0

section
variable [Fintype C] [Fintype (Label C)]

omit [Fintype (Label C)] in
private theorem char (l : Label C) :
    ∑ x : C, sign (l x) = if l = 0 then (Fintype.card C : ℤ) else 0 := by
  have z : (∀ x, l x = 0) ↔ l = 0 := ⟨fun h => AddMonoidHom.ext h, by rintro rfl; intro; rfl⟩
  simp only [orthogonal, z]

private theorem card : Fintype.card (Label C) = Fintype.card C := by
  have dual (x : C) : ∑ l : Label C, sign (l x) =
      if x = 0 then (Fintype.card (Label C) : ℤ) else 0 := by
    let f : Label C →+ ZMod 2 := ⟨⟨fun l => l x, rfl⟩, fun _ _ => rfl⟩
    have z : (∀ l, f l = 0) ↔ x = 0 := by
      constructor
      · intro h
        exact Subtype.ext (funext fun i => h (col C i))
      · intro h l
        change l x = 0
        rw [h,map_zero]
    exact (orthogonal f).trans (by simp only [z])
  have h := sum_comm (s := (univ : Finset C)) (t := (univ : Finset (Label C)))
    (f := fun x l => sign (l x))
  simp_rw [dual, char] at h
  simpa using h

private def wave (x : C) : ℤ := ∑ l : Label C, count C l * sign (l x)

omit [Fintype C] in
private theorem square (x : C) :
    (F C x)^2 = (n:ℤ) + 2 * wave C x := by
  let f (i j : Fin n) := if i < j then sign (x.val i) * sign (x.val j) else (0 : ℤ)
  have w : wave C x = ∑ i, ∑ j, f i j := by
    unfold wave count
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    change (∑ l : Label C, (if i < j ∧ col C i + col C j = l then (1:ℤ) else 0) * sign (l x)) = _
    by_cases h : i < j
    · simp [h, f, ite_mul, AddMonoidHom.add_apply, sign_add, col]
    · simp [h, f]
  have part (i j : Fin n) : sign (x.val i)*sign (x.val j) =
      (if i = j then 1 else 0) + f i j + f j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,h.ne,not_lt.mpr h.le]
    · subst j; simp [f,sign]; split <;> norm_num
    · simp [f,h,h.ne',not_lt.mpr h.le,mul_comm]
  have rev : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [w,F,sq,sum_mul]
  conv_lhs => simp only [mul_sum,part,sum_add_distrib,rev]
  simp
  ring

private theorem transform (l : Label C) :
    ∑ x : C, wave C x * sign (l x) = (Fintype.card C : ℤ) * count C l := by
  have piece (u : Label C) :
      ∑ x : C, count C u * sign (u x) * sign (l x) =
        if u=l then count C u * (Fintype.card C : ℤ) else 0 := by
    have z : u + l = 0 ↔ u = l := by
      constructor
      · intro h
        apply AddMonoidHom.ext
        intro x
        exact (by decide : ∀ a b : ZMod 2, a+b=0 → a=b) _ _ (DFunLike.congr_fun h x)
      · rintro rfl
        apply AddMonoidHom.ext
        intro x
        exact (by decide : ∀ a : ZMod 2, a+a=0) (u x)
    simp only [mul_assoc, ← sign_add, ← AddMonoidHom.add_apply, ← mul_sum]
    rw [char,z]
    split <;> simp
  unfold wave
  simp only [sum_mul]
  rw [sum_comm]
  simp_rw [piece]
  simp [mul_comm]


private theorem equations (t h : ℤ)
    (hw : ∀ x : C, x ≠ 0 → (n:ℤ)-2*(wt x.val : ℤ) = 0 ∨ ((n:ℤ)-2*(wt x.val : ℤ))^2 = t^2) :
    ∃ Q : ℤ,
      4*(Fintype.card C:ℤ)*Q = (n:ℤ)^4 + t^2*((Fintype.card C:ℤ)*(n+2*count C 0)-(n:ℤ)^2)
        - (Fintype.card C:ℤ)*(n+2*count C 0)^2 ∧
      0 ≤ Q - (2*h+1)*(wave C 0-count C 0) + h*(h+1)*((Fintype.card C:ℤ)-1) := by
  have pl : ∑ x : C, wave C x ^ 2 =
      (Fintype.card C : ℤ) * ∑ l : Label C, (count C l)^2 := by
    have expand (x : C) : wave C x ^ 2 =
        ∑ l : Label C, count C l * (wave C x * sign (l x)) := by
      simp_rw [mul_left_comm (count C _) (wave C x)]
      rw [← mul_sum, sq]
      rfl
    simp_rw [expand]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro l _
    rw [← mul_sum,transform]
    ring
  have av := transform C 0

  simp only [AddMonoidHom.zero_apply,sign,ite_true,mul_one] at av
  have row (x : C) :
      (n:ℤ)^2 + 4*n*wave C x + 4*wave C x^2 =
      t^2 * ((n:ℤ) + 2*wave C x) + if x = 0 then (n:ℤ)^4-t^2*(n:ℤ)^2 else 0 := by
    have eq := square C x
    rw [F_eq] at eq
    have id : (n:ℤ)^2 + 4*n*wave C x + 4*wave C x^2 = ((n:ℤ)+2*wave C x)^2 := by ring
    rw [id, ← eq]
    by_cases e : x = 0
    · subst x; simp [wt]; ring
    rw [ite_eq_right e]
    rcases hw x e with a|a <;> simp [a]; ring
  refine ⟨(∑ l : Label C, count C l ^ 2) - count C 0 ^ 2, ?_, ?_⟩
  · have a := sum_congr (s₁ := univ) rfl (fun x _ => row x)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,av,pl,sum_ite_eq',mem_univ,ite_true] at a
    linarith only [a]
  · have gap (l : Label C) : 0 ≤ count C l ^ 2 - (2*h+1)*count C l + h*(h+1) := by
      rcases le_or_gt (count C l) h with a|a
      · nlinarith [mul_nonneg (show 0 ≤ h-count C l by omega) (show 0 ≤ h+1-count C l by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ count C l-h by omega) (show 0 ≤ count C l-h-1 by omega)]
    have a := single_le_sum (s := univ) (f := fun l => count C l ^ 2 - (2*h+1)*count C l + h*(h+1))
      (fun l _ => gap l) (mem_univ 0)
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,card C,nsmul_eq_mul] at a
    simp [wave,sign]
    linarith only [a]
end

def pairs : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ (∀ x : C, x.val i = x.val j) then (1:ℤ) else 0

theorem moments (k : ℕ) (t h M : ℤ) (dim : Module.finrank (ZMod 2) C = k)
    (mass : 2*M = (n:ℤ)^2-n)
    (hw : ∀ x : C, x ≠ 0 → (n:ℤ)-2*(wt x.val : ℤ) = 0 ∨ ((n:ℤ)-2*(wt x.val : ℤ))^2 = t^2) :
    ∃ Q : ℤ, 4*(2:ℤ)^k*Q = (n:ℤ)^4 + t^2*(2^k*(n+2*pairs C)-(n:ℤ)^2)
        - 2^k*(n+2*pairs C)^2 ∧
      0 ≤ Q - (2*h+1)*(M-pairs C) + h*(h+1)*((2:ℤ)^k-1) := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have zero : wave C 0 = M := by
    have a := square C 0
    rw [F_eq] at a
    simp [wt] at a
    linarith
  have eq : pairs C = count C 0 := by
    have hit (i j : Fin n) : col C i + col C j = 0 ↔ ∀ x : C, x.val i = x.val j := by
      constructor
      · intro he x
        exact (by decide : ∀ a b : ZMod 2, a+b=0 → a=b) _ _ (DFunLike.congr_fun he x)
      · intro he
        apply AddMonoidHom.ext
        intro x
        exact (by decide : ∀ a b : ZMod 2, a=b → a+b=0) _ _ (he x)
    unfold pairs count
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs with a b b
    · rfl
    · exact (b ⟨a.1,(hit i j).mpr a.2⟩).elim
    · exact (a ⟨b.1,(hit i j).mp b.2⟩).elim
    · rfl

  have res := equations C t h hw
  rw [zero,Module.card_eq_pow_finrank (K := ZMod 2),dim,ZMod.card] at res
  rw [eq]
  simpa using res
end
end ThreeWeight.General.Pairs
