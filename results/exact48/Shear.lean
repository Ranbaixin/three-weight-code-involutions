module
public import Unrestricted
import Mathlib.Tactic.Ring

/-! The fourth parallel section of a cubic sign. No frequency bounds or
normalization at zero are needed. The three other origins are arbitrary. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias
open scoped Classical

abbrev B := ZMod 2
variable {G H : Type} [AddCommGroup G] [Module B G] [AddCommGroup H] [Module B H]

theorem twice (x : G) : x+x=0 := by
  have : (1+1:B) = 0 := by decide
  simpa [add_smul] using congrArg (fun s : B => s • x) this

theorem sign_mul (x y : B) : bitSign (x+y) = bitSign x * bitSign y := by
  exact (by decide : ∀ x y, bitSign (x+y) = bitSign x * bitSign y) x y

theorem to_linear {χ : G → ℤ} (s : IsSign χ) (a : ∀ x y, χ (x+y) = χ x * χ y) :
    ∃ l : G →ₗ[B] B, ∀ v, χ v = bitSign (l v) := by
  have z : χ 0 = 1 := by
    have t := a 0 0
    rw [zero_add] at t
    rcases s 0 with e|e
    · exact e
    rw [e] at t
    omega
  let t (x : G) : B := if χ x = 1 then 0 else 1
  let l : G →ₗ[B] B := {
    toFun := t
    map_add' := by
      intro x y
      rcases s x with h|h <;> rcases s y with k|k <;> simp [t,a,h,k]
      decide
    map_smul' := by
      intro r x
      rcases (by decide : ∀ r : B, r=0 ∨ r=1) r with rfl|rfl <;> simp [t,z] }
  refine ⟨l, fun v => ?_⟩
  change χ v = bitSign (t v)
  rcases s v with h|h <;> simp [t,h,bitSign]

theorem parallel {g : G → ℤ} (s : IsSign g) (q : ∀ p, IsQuad (diff g p))
    (x y z : G) (L : H →ₗ[B] G) :
    ∃ (l : H →ₗ[B] B) (c : B), ∀ v,
      g (x+y+z+L v) * bitSign (l v+c) = g (x+L v) * g (y+L v) * g (z+L v) := by
  let w := x+y+z
  let p := y+z
  let r := x+z
  obtain ⟨χ,h,a,e⟩ := q p r
  obtain ⟨m,hm⟩ := to_linear h a
  obtain ⟨k,hk⟩ : ∃ k : B, diff (diff g p) r 0 = bitSign k := by
    rcases (s.diff_sign p).diff_sign r 0 with u|u
    · exact ⟨0,u⟩
    · exact ⟨1,u⟩
  refine ⟨m.comp L,m w+k,fun v => ?_⟩
  have E := e (w+L v)
  have p1 : w+L v+p = x+L v := by
    dsimp [w,p]
    rw [show x+y+z+L v+(y+z)=x+L v+(y+y)+(z+z) by ac_rfl,twice,twice,add_zero,add_zero]
  have r1 : w+L v+r = y+L v := by
    dsimp [w,r]
    rw [show x+y+z+L v+(x+z)=y+L v+(x+x)+(z+z) by ac_rfl,twice,twice,add_zero,add_zero]
  have both : y+L v+p = z+L v := by
    dsimp [p]
    rw [show y+L v+(y+z)=z+L v+(y+y) by ac_rfl,twice,add_zero]
  rw [hk,hm,map_add,sign_mul,diff,diff,diff,p1,r1,both] at E
  change g (w+L v) * bitSign (m (L v)+(m w+k)) = _
  have sq : g (w+L v) * g (w+L v) = 1 := by
    rcases s (w+L v) with i|i <;> rw [i] <;> decide
  rw [sign_mul,sign_mul]
  calc
    _ = g (w+L v) * (bitSign k * (bitSign (m w) * bitSign (m (L v)))) := by ring
    _ = (g (w+L v) * g (w+L v)) * (g (x+L v) * g (y+L v) * g (z+L v)) := by rw [← E]; ring
    _ = _ := by rw [sq,one_mul]

theorem fourth {g : G → ℤ} (s : IsSign g) (q : ∀ p, IsQuad (diff g p))
    (x y z u : G) (L : H →ₗ[B] G) (toggle : ∀ v, g (x+y+z+L v+u) = -g (x+y+z+L v)) :
    ∃ (l : H →ₗ[B] B) (c : B), ∀ v (b : B),
      g (x+y+z+L v+(b+(l v+c)) • u) = g (x+L v) * g (y+L v) * g (z+L v) * bitSign b := by
  obtain ⟨l,c,E⟩ := parallel s q x y z L
  refine ⟨l,c,fun v b => ?_⟩
  have T (r : B) : g (x+y+z+L v+r • u) = g (x+y+z+L v)*bitSign r := by
    rcases (by decide : ∀ r : B, r=0 ∨ r=1) r with rfl|rfl <;> simp [toggle,bitSign]
  rw [T,sign_mul,← E]
  ring

def shear (l : H →ₗ[B] B) (c : B) : H × B ≃ H × B :=
  let f (z : H × B) := (z.1,z.2+(l z.1+c))
  have inv (z : H × B) : f (f z) = z := by
    dsimp [f]
    rw [add_assoc,twice,add_zero]
  ⟨f,f,inv,inv⟩

theorem shear_affine (l : H →ₗ[B] B) (c : B) (v w : H × B) :
    shear l c (v+w) + shear l c 0 = shear l c v + shear l c w := by
  ext <;> simp [shear]
  ring

end ThreeWeight.Unrestricted.Four
