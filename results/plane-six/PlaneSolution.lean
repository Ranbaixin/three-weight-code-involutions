module
public import Plane
public import Extremal
@[expose] public section
open ThreeWeight Finset
open scoped Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
theorem planeMaximum :
    IsGreatest {k : ℕ | ∃ C : Code, Module.finrank (ZMod 2) C = 8 ∧ AllowedWeights C ∧
      ∃ (a b d : Position) (S : Finset Position), S.card = k ∧
        ∀ x : C, x.val b = x.val a → x.val d = x.val a →
          ∀ j ∈ S, x.val j = x.val a} 6 := by
  constructor
  · refine ⟨Sharp.generator.range,Sharp.spec.1,Sharp.spec.2.2,0,2,4,{0,1,2,3,4,5},by decide,?_⟩
    rintro ⟨_,x,rfl⟩ hb hd j hj
    change Sharp.encode x 2 = Sharp.encode x 0 at hb
    change Sharp.encode x 4 = Sharp.encode x 0 at hd
    change Sharp.encode x j = Sharp.encode x 0
    have h (i : Position) (hi : i ∈ ({0,2,4} : Finset Position)) :
        Sharp.encode x (i+1) = Sharp.encode x i := by
      have row : ∀ k ∈ ({0,2,4} : Finset Position), ∀ r,
          Sharp.rows r (k+1) = Sharp.rows r k := by decide +kernel
      simp only [Sharp.encode,Pi.add_apply,Pi.smul_apply,row i hi]
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact h 0 (by decide)
    · exact hb
    · exact (h 2 (by decide)).trans hb
    · exact hd
    · exact (h 4 (by decide)).trans hd
  · rintro _ ⟨C,dim,w,a,b,d,S,rfl,l⟩
    apply PairEnergy.Six.spanTwo C dim w a ![b,d] S
    intro x hx
    exact l x (hx 0) (hx 1)
