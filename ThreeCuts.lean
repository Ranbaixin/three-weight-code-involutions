module
public import SplitCoords
public import TwistFrame
import Mathlib.Tactic.Ring

/-! Put the three positive parallel cuts in the same coordinates. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Eight Finset Twist
open scoped Classical
set_option maxHeartbeats 3000000
variable {g : V → ℤ} {L : Six →ₗ[B] V}

theorem first_basis (s : IsSign g) (q : ∀ u, IsQuad (diff g u)) {x : V}
    (t : weightSum g L x= -36) :
    ∃ (E : Four.Plane ≃ₗ[B] Six) (o : Six), ∀ z, cut g L x (o+E z) = ref z.1 z.2 := by
  have k : SmallCubic (cut g L x) := ⟨Twist.size,Twist.dbl,fun _ => s _,cut_quad q L x,t⟩
  refine split_coords (k.shape ?_)
  intro v ne
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  exact ⟨(LinearMap.proj i : Six →ₗ[B] B).toAddMonoidHom,
    (bits _).resolve_left hi⟩

theorem second_basis (s : IsSign g) (q : ∀ u, IsQuad (diff g u)) {x : V}
    {E : Four.Plane ≃ₗ[B] Six} {o : Six}
    (ex : ∀ z, cut g L x (o+E z) = ref z.1 z.2) (y : V) :
    ∃ p : Four.Plane → ℤ, IsQuad p ∧ IsSign p ∧ total p=weightSum g L y ∧
      ∀ z, twist p z.1 z.2 = cut g L y (o+E z) := by
  let f := cut g L x
  let h := cut g L y
  let p := fun z : Four.Plane => f (o+E z) * h (o+E z)
  have w (z : Four.Plane) : twist p z.1 z.2 = h (o+E z) := by
    have k : f (o+E z) * f (o+E z) = 1 := sq (s _)
    unfold twist
    change -pole z.1 * pole z.2 * (f (o+E z) * h (o+E z)) = _
    rw [neg_mul,← show f (o+E z) = -(pole z.1 * pole z.2) from ex z,← mul_assoc,k,one_mul]
  refine ⟨p,compose_quad (cut_pair q L x y) E.toLinearMap.toAddMonoidHom o,?_,?_,w⟩
  · intro z
    have a : f (o+E z) = 1 ∨ f (o+E z)= -1 := s _
    have b : h (o+E z) = 1 ∨ h (o+E z)= -1 := s _
    rcases a with a|a <;> rcases b with b|b <;> simp [p,a,b]
  · unfold total
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (E.toEquiv.trans (Equiv.addLeft o)) _ _ w

theorem positive_triple (s : IsSign g) (q : ∀ u, IsQuad (diff g u)) {x y z : V}
    (tx : weightSum g L x= -36)
    (t : (weightSum g L y= -28 ∧ weightSum g L z= -28) ∨
      (weightSum g L y= -36 ∧ weightSum g L z= -20)) :
    ∃ (E : Four.Plane ≃ₗ[B] Six) (i j k : Six) (n : Template), ∀ v,
      cut g L x (i+E v) = ref v.1 v.2 ∧
      cut g L y (j+E v) = middle n v ∧ cut g L z (k+E v) = lastSlice n v := by
  obtain ⟨E,o,e⟩ := first_basis s q tx
  obtain ⟨p,hp,sp,tp,ep⟩ := second_basis s q e y
  obtain ⟨r,hr,sr,tr,er⟩ := second_basis s q e z
  obtain ⟨a,b,c,d,A,n,k,w⟩ := six_triples hp sp hr sr (by rw [tp,tr]; exact t)
  refine ⟨A.trans E,o,o+E (a,b),o+E (c,d),n,fun v => ?_⟩
  refine ⟨(e (A v)).trans (k v),?_,?_⟩
  · rw [← (w v).1]
    change cut g L y _ = twist p ((A v+(a,b)).1) ((A v+(a,b)).2)
    rw [ep,map_add,add_comm (E (A v)),add_assoc]
    rfl
  · rw [← (w v).2]
    change cut g L z _ = twist r ((A v+(c,d)).1) ((A v+(c,d)).2)
    rw [er,map_add,add_comm (E (A v)),add_assoc]
    rfl

end ThreeWeight.Unrestricted.Four
