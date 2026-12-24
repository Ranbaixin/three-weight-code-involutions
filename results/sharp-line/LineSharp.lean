module
public import LineProjection
public import Extremal
@[expose] public section
open ThreeWeight Finset
open scoped Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
theorem lineMaximum :
    IsGreatest {k : ℕ | ∃ C : Code, Module.finrank (ZMod 2) C = 8 ∧ AllowedWeights C ∧
      ∃ (a b : Position) (S : Finset Position), S.card = k ∧
        ∀ x : C, x.val b = x.val a →
          ∀ j ∈ S, x.val j = x.val a} 4 := by
  constructor
  · refine ⟨Sharp.generator.range,Sharp.spec.1,Sharp.spec.2.2,0,2,{0,1,2,3},by decide,?_⟩
    rintro ⟨_,x,rfl⟩ hb j hj
    change Sharp.encode x 2 = Sharp.encode x 0 at hb
    change Sharp.encode x j = Sharp.encode x 0
    have h (i : Position) (hi : i ∈ ({0,2,4} : Finset Position)) :
        Sharp.encode x (i+1) = Sharp.encode x i := by
      have row : ∀ k ∈ ({0,2,4} : Finset Position), ∀ r,
          Sharp.rows r (k+1) = Sharp.rows r k := by decide +kernel
      simp only [Sharp.encode,Pi.add_apply,Pi.smul_apply,row i hi]
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · rfl
    · exact h 0 (by decide)
    · exact hb
    · exact (h 2 (by decide)).trans hb
  · rintro _ ⟨C,dim,hw,a,b,S,rfl,h⟩
    by_cases d : ∃ x : C, x.val b ≠ x.val a
    · exact Obstruction.selected C dim hw a b S (fun j hj x e => h x e j hj) d
    push Not at d
    have other : ∃ v : Position, ∃ x : C, x.val v ≠ x.val a := by
      by_contra! y
      have t := Obstruction.add_position C dim hw a a univ (fun j _ x _ => y j x) a
      simp [Position] at t
    obtain ⟨v,hv⟩ := other
    exact Obstruction.selected C dim hw a v S (fun j hj x _ => h x (d x) j hj) hv
