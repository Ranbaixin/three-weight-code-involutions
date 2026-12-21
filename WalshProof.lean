module
public import FastWalsh
import Mathlib.Tactic.Ring

/-! Relate the recursive computation to the genuine Walsh sum. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Twist Bias Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

variable {n : ℕ}

def chr (u : Cube n) : Cube n →ₗ[B] B where
  toFun x := ∑ i, u i * x i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' r x := by simp [mul_left_comm,Finset.mul_sum]

theorem head_chr (u : Cube (n+1)) (b : B) (v : Cube n) :
    chr u (Fin.cons b v) = u 0 * b + chr (Fin.tail u) v := by
  change (∑ i, u i * (Fin.cons b v : Cube (n+1)) i) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

theorem tail_read (n t : ℕ) : Fin.tail (readCube (n+1) t)=readCube n t := by
  funext i
  simp only [readCube,Fin.tail,Fin.val_succ]
  simp only [show n+1-1-(i.val+1)=n-1-i.val by omega]

theorem coeff_eq (p t n a : ℕ) :
    coeff p t n a =
      ∑ x : Cube n, signAt p (a + address n x) * bitSign (chr (readCube n t) x) := by
  induction n generalizing a with
  | zero =>
    simp [coeff,address,chr,bitSign]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bit))
      (fun x => signAt p (a + address (n+1) x) * bitSign (chr (readCube (n+1) t) x)),
      Fintype.sum_prod_type]
    have all : (univ : Finset Bit) = {0,1} := by decide
    rw [all,sum_insert (by simp),sum_singleton]
    have eq (b : B) : (∑ v : Cube n,
        signAt p (a+address (n+1) (Fin.cons b v)) *
          bitSign (chr (readCube (n+1) t) (Fin.cons b v))) =
        bitSign (readCube (n+1) t 0*b) * coeff p t n (a+b.val*2^n) := by
      rw [ih,mul_sum]
      apply sum_congr rfl
      intro v _
      rw [address,Fin.cons_zero,Fin.tail_cons,head_chr,tail_read,sign_mul,add_assoc]
      ring
    change (coeff p t (n+1) a) =
      (∑ v : Cube n, signAt p (a+address (n+1) (Fin.cons 0 v)) *
        bitSign (chr (readCube (n+1) t) (Fin.cons 0 v))) +
      (∑ v : Cube n, signAt p (a+address (n+1) (Fin.cons 1 v)) *
        bitSign (chr (readCube (n+1) t) (Fin.cons 1 v)))
    rw [eq,eq,coeff]
    cases e : t.testBit n <;> simp [readCube,e,bitSign,sub_eq_add_neg,B,Bit,show (1:ZMod 2).val=1 from rfl]

theorem read_right : ∀ i : Fin 512, address 9 (readCube 9 i.val) = i.val := by
  decide +kernel

noncomputable def listV : Fin 512 ≃ V := Equiv.ofBijective (fun i => readCube 9 i.val)
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j h => Fin.ext ((read_right i).symm.trans
      ((congrArg (address 9) h).trans (read_right j))),by rw [Fintype.card_fin,card]⟩)

end ThreeWeight.Unrestricted.Four
