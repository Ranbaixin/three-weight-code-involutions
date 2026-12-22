module
public import Invariant
import Mathlib.Tactic.Ring

/-! Any sum of binary monomials of degree at most three gives a cubic sign. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Twist Bias
set_option maxHeartbeats 2400000

theorem sign_diff (f : V → B) (u : V) :
    diff (fun x => bitSign (f x)) u = fun x => bitSign (Twist.delta u f x) := by
  funext x
  rw [diff,Twist.delta,sign_mul,mul_comm]

theorem cubic_sign {p : V → B} (h : Van 4 p) (u : V) :
    IsQuad (diff (fun x => bitSign (p x)) u) := by
  rw [sign_diff]
  intro v
  rw [sign_diff]
  let d := Twist.delta v (Twist.delta u p)
  refine ⟨fun x => bitSign (d x+d 0),fun _ => sign_options _,?_,?_⟩
  · intro x y
    rw [← sign_mul]
    have e := h u v y x 0
    change Twist.delta x (Twist.delta y d) 0 = 0 at e
    simp only [Twist.delta,zero_add] at e
    apply congrArg bitSign
    exact (by decide : ∀ a b c d : B, a+b+(c+d)=0 → a+d=b+d+(c+d)) _ _ _ _ e
  · intro x
    change bitSign (d x)=bitSign (d 0)*bitSign (d x+d 0)
    rw [← sign_mul,add_left_comm,twice,add_zero]

inductive Mon where
  | unit
  | lin (i : Fin 9)
  | pair (i j : Fin 9)
  | triple (i j k : Fin 9)

def Mon.eval : Mon → V → B
  | .unit, _ => 1
  | .lin i, x => x i
  | .pair i j, x => x i*x j
  | .triple i j k, x => x i*x j*x k

def poly : List Mon → V → B
  | [], _ => 0
  | m::ms, x => m.eval x + poly ms x

theorem higher {f : V → B} {n : ℕ} (h : Van n f) : Van (n+1) f :=
  fun v => vsum (vshift h v) h

theorem lin_two (i : Fin 9) : Van 2 (fun x : V => x i) := by
  intro u v x
  simp only [Twist.delta,Pi.add_apply]
  exact (by decide : ∀ x v u : B, x+v+u+(x+v)+(x+u+x)=0) _ _ _

theorem degree4 (ms : List Mon) : Van 4 (poly ms) := by
  induction ms with
  | nil => exact vzero _
  | cons m ms ih =>
    have hm : Van 4 m.eval := by
      cases m with
      | unit =>
        have c : Van 1 (fun _ : V => (1:B)) := fun _ _ => by change (1:B)+1=0; decide
        exact higher (higher (higher c))
      | lin i => exact higher (higher (lin_two i))
      | pair i j => exact higher (vprod (lin_two i) (lin_two j))
      | triple i j k => exact vprod (vprod (lin_two i) (lin_two j)) (lin_two k)
    exact vsum hm ih

def admissible (g : V → ℤ) : Prop :=
  IsSign g ∧ (∀ u, IsQuad (diff g u)) ∧ ∑ x, g x = -184

theorem good {i : Fin 8} {p : ℕ} (input : Matches p (representative i))
    (mass : coeff p 0 9 0= -184) (ms : List Mon)
    (check : ∀ t : Fin 512, bitSign (poly ms (readCube 9 t.val)) = signAt p t.val) :
    admissible (representative i) := by
  have eq : representative i = fun x => bitSign (poly ms x) := by
    funext x
    obtain ⟨j,rfl⟩ := listV.surjective x
    exact (input j).symm.trans (check j).symm
  refine ⟨?_,?_,(match_sum input).symm.trans mass⟩
  · rw [eq]
    exact fun _ => sign_options _
  rw [eq]
  exact cubic_sign (degree4 ms)

end ThreeWeight.Unrestricted.Four
