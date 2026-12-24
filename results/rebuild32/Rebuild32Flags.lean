module
public import Rebuild32FlagsMove

/-! Transport of ordered adjacent parents of different types together
with one arbitrary coordinate, in the pullback convention. -/
@[expose] public section
namespace ThreeWeight.General.Rebuild32
open Sep32 Sharp32 Sharp32.Orbit32 Mass32 Deep32 Hyper32 Peer32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {D E U V : Space 32}

private theorem ordered_flags (a : Adj D E) (b : Adj U V)
    (d : Equivalent D D3) (e : Equivalent E D5)
    (u : Equivalent U D3) (v : Equivalent V D5) (i j : Fin 32) :
    ∃ p : P, Carries D U p ∧ Carries E V p ∧ p j = i := by
  obtain ⟨p,hp,ep⟩ := shared_parent a d e
  obtain ⟨q,hq,eq⟩ := shared_parent b u v
  let t := Odd32.join (p i) (q j)
  have first := hp.symm.trans ((addPoint_parent D3 (.inl rfl) t).trans hq)
  have step : Carries D5 V (matchPerm * (addPoint t * q)) := by
    rw [← mul_assoc,match_add,mul_assoc]
    exact (addPoint_parent D5 (.inr rfl) (matchPerm t)).trans eq
  have second := ep.symm.trans step
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at second
  refine ⟨_,first,second,?_⟩
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,show addPoint t (q j) = p i from addPoint_hit _ _]
  exact p.symm_apply_apply i

/-- Two ordered cross-type edges with equivalent first parents have one
simultaneous equivalence taking any prescribed target label to its source. -/
theorem cross_flags (a : Adj D E) (b : Adj U V) (m : ¬ Equivalent D E)
    (n : ¬ Equivalent U V) (s : Equivalent D U) (i j : Fin 32) :
    ∃ p : P, Carries D U p ∧ Carries E V p ∧ p j = i := by
  rcases a.1.cases with d|d
  · have u := s.symm.trans d
    have e := a.2.1.cases.resolve_left (fun h => m (d.trans h.symm))
    have v := b.2.1.cases.resolve_left (fun h => n (u.trans h.symm))
    exact ordered_flags a b d e u v i j
  · have u := s.symm.trans d
    have e := a.2.1.cases.resolve_right (fun h => m (d.trans h.symm))
    have v := b.2.1.cases.resolve_right (fun h => n (u.trans h.symm))
    obtain ⟨p,f,g,c⟩ := ordered_flags a.flip b.flip e d v u i j
    exact ⟨p,g,f,c⟩

end
end ThreeWeight.General.Rebuild32
