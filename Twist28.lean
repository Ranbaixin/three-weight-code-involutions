module
public import Twist20

/-! A single change of basis for both -28 slices. Only one swap is allowed. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Eight
open scoped Classical
set_option maxHeartbeats 2700000

noncomputable def first28 (z : Plane) :=
  both z.1 z.2 z.1.1 z.2.1
noncomputable def next28 (r : Fin 3) (z : Plane) : ℤ :=
  match r with
  | 0 => first28 z
  | 1 => both z.1 z.2 z.1.1 z.2.2.1
  | 2 => both z.1 z.2 z.1.2.1 z.2.2.1

theorem both_change (L R : Tri ≃ₗ[B] Tri) (x y : Tri) (u v : B) :
    both (L x) (R y) u v = both x y u v := by
  rw [both,keep_pole,keep_pole]; rfl

theorem both_swap (x y : Tri) (u v : B) : both y x v u = both x y u v := by
  unfold both
  rw [mul_comm (pole y),mul_comm v,add_comm v]

theorem pair28 {p q r s : Dual} (hp : p≠0) (hq : q≠0) (hr : r≠0) (hs : s≠0) :
    ∃ (E : Change) (n : Fin 3), keeps E ∧ ∀ z,
      both (E z).1 (E z).2 (p (E z).1) (q (E z).2)=first28 z ∧
      both (E z).1 (E z).2 (r (E z).1) (s (E z).2)=next28 n z := by
  by_cases a : p=r
  · subst r
    obtain ⟨L,l⟩ := single hp
    by_cases b : q=s
    · subst s
      obtain ⟨R,h⟩ := single hq
      refine ⟨axes L R,0,keep_axes L R,fun z => ?_⟩
      change both (L z.1) (R z.2) (p (L z.1)) (q (R z.2)) = _ ∧
        both (L z.1) (R z.2) (p (L z.1)) (q (R z.2)) = _
      rw [both_change,l,h]
      exact ⟨rfl,rfl⟩
    obtain ⟨R,h⟩ := pair_frame hq hs b
    refine ⟨axes L R,1,keep_axes L R,fun z => ?_⟩
    change both (L z.1) (R z.2) (p (L z.1)) (q (R z.2)) = _ ∧
      both (L z.1) (R z.2) (p (L z.1)) (s (R z.2)) = _
    rw [both_change,both_change,l,(h _).1,(h _).2]
    exact ⟨rfl,rfl⟩
  obtain ⟨L,l⟩ := pair_frame hp hr a
  by_cases b : q=s
  · subst s
    obtain ⟨R,h⟩ := single hq
    refine ⟨swapAxes L R,1,keep_swap L R,fun z => ?_⟩
    change both (L z.2) (R z.1) (p (L z.2)) (q (R z.1)) = _ ∧
      both (L z.2) (R z.1) (r (L z.2)) (q (R z.1)) = _
    rw [both_change,both_change,(l _).1,(l _).2,h,
      both_swap z.1 z.2,both_swap z.1 z.2]
    exact ⟨rfl,rfl⟩
  obtain ⟨R,h⟩ := pair_frame hq hs b
  refine ⟨axes L R,2,keep_axes L R,fun z => ?_⟩
  change both (L z.1) (R z.2) (p (L z.1)) (q (R z.2)) = _ ∧
    both (L z.1) (R z.2) (r (L z.1)) (s (R z.2)) = _
  rw [both_change,both_change,(l _).1,(l _).2,(h _).1,(h _).2]
  exact ⟨rfl,rfl⟩

theorem two28 {q r : Plane → ℤ}
    (hq : IsQuad q) (sq : IsSign q) (tq : total q= -28)
    (hr : IsQuad r) (sr : IsSign r) (tr : total r= -28) :
    ∃ (a b c d : Tri) (E : Change) (n : Fin 3), keeps E ∧
      ∀ z, shifted q a b (E z)=first28 z ∧ shifted r c d (E z)=next28 n z := by
  obtain ⟨a,b,l,m,hl,hm,h⟩ := shape28 hq sq tq
  obtain ⟨c,d,p,s,hp,hs,g⟩ := shape28 hr sr tr
  obtain ⟨E,n,ke,y⟩ := pair28 hl hm hp hs
  exact ⟨a,b,c,d,E,n,ke,fun z => by rw [h,g]; exact y z⟩

end ThreeWeight.Unrestricted.Four
