module
public import Peer32Polar
public import Peer32Neighbours
public import Peer32Poles

/-! A graph symmetry between the two classes, induced by contragredience. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

namespace Polar
open Group32 Metric
variable {A B C D E U V : Space 32} {p q r s : P}

def Mirror (D E : Space 32) : Prop :=
  ∃ A B : Space 32, ∃ p q : P, Poles A B ∧ Coupled p q ∧ Carries A D p ∧ Carries B E q

theorem Mirror.inv (z : Mirror D E) : Mirror E D := by
  obtain ⟨A,B,p,q,h,u,a,b⟩ := z
  exact ⟨B,A,q,p,h.flip,u.swap,b,a⟩

private theorem same_pole (v : Standard A) (w : Standard B)
    (h : Equivalent A B) : A = B := by
  rcases v with rfl|rfl <;> rcases w with rfl|rfl
  · rfl
  · exact (inequivalent h).elim
  · exact (inequivalent h.symm).elim
  · rfl

private theorem other (a : Poles A B) (c : Poles A C) : B = C := by
  have e : D3 ≠ D5 := Poles.distinct (.inl ⟨rfl,rfl⟩)
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases c with ⟨u,rfl⟩|⟨u,rfl⟩
  · rfl
  · exact (e u).elim
  · exact (e u.symm).elim
  · rfl

theorem Mirror.unique (z : Mirror D E) (y : Mirror D U) : E = U := by
  obtain ⟨A,B,p,q,h,t,a,b⟩ := z
  obtain ⟨C,F,r,s,k,u,c,d⟩ := y
  obtain rfl := same_pole h.std k.std (same (a.trans c.symm))
  obtain rfl := other h k
  have g (Y : Space 32) (l : Standard Y) : isometries Y = isometries D3 := by
    rcases l with rfl|rfl
    · rfl
    · exact (common_group card3 card5).symm
  have j : p*r⁻¹ ∈ isometries A := a.trans c.symm
  rw [g A h.std] at j
  have x := stabilizer (t.mul u.inv) j
  rw [← g B h.flip.std] at x
  have eq := (show Carries B B (q*s⁻¹) from x).trans d
  rw [inv_mul_cancel_right] at eq
  exact carries_unique_image b eq

theorem Mirror.next (z : Mirror D E) (t : Across D U) :
    ∃ V, Across E V ∧ Mirror U V := by
  obtain ⟨A,B,p,q,h,c,a,b⟩ := z
  rw [← fixed a] at t
  rw [← fixed b]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨x,rfl⟩ := neighbours35 t
    exact ⟨_,edge53 q (-x),D5,D3,_,_,.inr ⟨rfl,rfl⟩,
      aligned.mul ((semilinear x 0).mul c),act _ _,act _ _⟩
  · obtain ⟨x,rfl⟩ := neighbours53 t
    exact ⟨_,edge35 q (-x) 0,D3,D5,_,_,.inl ⟨rfl,rfl⟩,
      aligned.swap.mul ((semilinear x 0).mul c),act _ _,act _ _⟩

def reflect (D : Space 32) : Space 32 :=
  if h : ∃ E, Mirror D E then Classical.choose h else D

theorem reflected (h : Mirror D E) : reflect D = E := by
  have e : ∃ E, Mirror D E := ⟨_,h⟩
  simpa only [reflect,dite_eq_left e] using (Classical.choose_spec e).unique h

theorem twice (D : Space 32) : reflect (reflect D) = D := by
  by_cases v : ∃ E, Mirror D E
  · obtain ⟨E,h⟩ := v
    rw [reflected h,reflected h.inv]
  · have q : reflect D = D := by simp [reflect,v]
    exact (congrArg reflect q).trans q

theorem reflect_base : reflect D3 = D5 :=
  reflected ⟨D3,D5,_,_,.inl ⟨rfl,rfl⟩,Coupled.unit,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem flip_edge (h : Across D E) : Across (reflect D) (reflect E) := by
  by_cases s : ∃ U, Mirror D U
  · obtain ⟨U,k⟩ := s
    obtain ⟨V,t,b⟩ := k.next h
    rwa [reflected k,reflected b]
  · have u : ¬ ∃ V, Mirror E V := by
      rintro ⟨V,e⟩
      obtain ⟨U,_,m⟩ := e.next h.flip
      exact s ⟨U,m⟩
    simpa only [reflect,dite_eq_right s,dite_eq_right u] using h

theorem flip_walk {n : ℕ} (h : Walk n D E) : Walk n (reflect D) (reflect E) := by
  obtain ⟨f,a,b,k⟩ := h
  exact ⟨fun j => reflect (f j),congrArg reflect a,congrArg reflect b,
    fun i hi => flip_edge (k i hi)⟩

def reflection : Equiv.Perm (Space 32) := ⟨reflect,reflect,twice,twice⟩

theorem transport_count (n : ℕ) :
    Nat.card {E : Space 32 // Walk n D3 E} = Nat.card {E : Space 32 // Walk n D5 E} := by
  refine Nat.card_congr (Equiv.subtypeEquiv reflection ?_)
  intro E
  change Walk n D3 E ↔ Walk n D5 (reflect E)
  rw [← reflect_base]
  refine ⟨flip_walk,fun a => ?_⟩
  simpa only [twice] using flip_walk a

end Polar

end
end ThreeWeight.General.Peer32
