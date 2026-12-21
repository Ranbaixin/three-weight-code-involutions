module
public import FiveTypes

/-! Two independent covectors on three bits can be normalized together.
A triangular frame also gives coordinates adapted to a mixed quadratic form. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Eight
open scoped Classical
set_option maxHeartbeats 1800000

theorem bits (x : B) : x=0 ∨ x=1 := (by decide : ∀ a : B, a=0 ∨ a=1) x

theorem unit_at {p : Dual} (hp : p≠0) : ∃ u, p u=1 := by
  by_contra! h
  exact hp (LinearMap.ext fun x => (bits (p x)).resolve_right (h x))

theorem unit_away {p q : Dual} (hp : p≠0) (hq : q≠0) (d : p≠q) :
    ∃ x, p x=1 ∧ q x=0 := by
  obtain ⟨v,hv⟩ := unit_at hq
  by_contra! no
  have k (x : Tri) (h : q x = 0) : p x = 0 :=
    (bits _).resolve_right fun t => no x t h
  have a (x : Tri) : p x = q x * p v := by
    rcases bits (q x) with z|z
    · rw [z,zero_mul]; exact k x z
    have t := k (x+v) (by rw [map_add,z,hv,twice])
    rw [map_add] at t
    rw [z,one_mul,← add_zero (p x),← twice (p v),← add_assoc,t,zero_add]
  rcases bits (p v) with z|z
  · exact hp (LinearMap.ext fun x => by rw [a,z,mul_zero]; rfl)
  · exact d (LinearMap.ext fun x => by rw [a,z,mul_one])

def from_axes (u v w : Tri) : Tri →ₗ[B] Tri where
  toFun x := x.1 • u + x.2.1 • v + x.2.2 • w
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; ac_rfl
  map_smul' c x := by rcases bits c with e|e <;> subst c <;> simp

theorem frame {Z : Type} [AddCommGroup Z] [Module B Z]
    (p : Dual) (a : Tri →ₗ[B] Z) (u v w : Tri)
    (pu : p u=1) (pv : p v=0) (pw : p w=0) (av : a v≠0) (aw : a w=0)
    (hw : w≠0) :
    ∃ e : Tri ≃ₗ[B] Tri, ∀ x : Tri, e x = x.1 • u + x.2.1 • v + x.2.2 • w := by
  have inj : Function.Injective (from_axes u v w) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨i,j,k⟩ h
    change i • u + j • v + k • w = 0 at h
    have hi : i=0 := by simpa [pu,pv,pw] using congrArg p h
    subst i
    rw [zero_smul,zero_add] at h
    have hj : j=0 := by
      apply (bits j).resolve_right
      intro e
      apply av
      simpa [e,aw] using congrArg a h
    subst j
    rw [zero_smul,zero_add] at h
    rcases bits k with e|e
    · subst k; rfl
    · exact (hw (by simpa [e] using h)).elim
  exact ⟨LinearEquiv.ofBijective _ ⟨inj,Finite.surjective_of_injective inj⟩,fun _ => rfl⟩

theorem pair_frame {p q : Dual} (hp : p≠0) (hq : q≠0) (d : p≠q) :
    ∃ e : Tri ≃ₗ[B] Tri, ∀ x, p (e x)=x.1 ∧ q (e x)=x.2.1 := by
  obtain ⟨u,pu,qu⟩ := unit_away hp hq d
  obtain ⟨v,qv,pv⟩ := unit_away hq hp (Ne.symm d)
  have small : ¬ Function.Injective (p.prod q) := by
    intro inj
    have t := Fintype.card_le_of_injective _ inj
    simp [Fintype.card_prod,B,ZMod.card] at t
  rw [injective_iff_map_eq_zero] at small
  push Not at small
  obtain ⟨w,e,hw⟩ := small
  have pw : p w=0 := congrArg Prod.fst e
  have qw : q w=0 := congrArg Prod.snd e
  obtain ⟨f,hf⟩ := frame p q u v w pu pv pw (by rw [qv]; decide) qw hw
  exact ⟨f, fun x => by simp [hf,pu,pv,pw,qu,qv,qw]⟩

end ThreeWeight.Unrestricted.Four
