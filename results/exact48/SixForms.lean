module
public import Twist28

/-! Six ordered triples on a *common* split six-dimensional section.
The first slice has already been put in the form ref. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Eight
open scoped Classical

abbrev Template := Fin 3 ⊕ Fin 3
noncomputable def middle : Template → Plane → ℤ
  | .inl _ => first28
  | .inr _ => fun z => ref z.1 z.2

noncomputable def lastSlice : Template → Plane → ℤ
  | .inl n => next28 n
  | .inr n => fun z => diag n z.1 z.2

theorem six_triples {q r : Plane → ℤ}
    (hq : IsQuad q) (sq : IsSign q) (hr : IsQuad r) (sr : IsSign r)
    (sums : (total q= -28 ∧ total r= -28) ∨ (total q= -36 ∧ total r= -20)) :
    ∃ (a b c d : Tri) (E : Change) (n : Template), keeps E ∧
      ∀ z, shifted q a b (E z)=middle n z ∧ shifted r c d (E z)=lastSlice n z := by
  rcases sums with ⟨x,y⟩|⟨x,y⟩
  · obtain ⟨a,b,c,d,E,n,k,w⟩ := two28 hq sq x hr sr y
    exact ⟨a,b,c,d,E,.inl n,k,w⟩
  obtain ⟨a,b,v⟩ := shape36 hq sq x
  obtain ⟨c,d,E,n,k,w⟩ := shape20 hr sr y
  exact ⟨a,b,c,d,E,.inr n,k,fun z => ⟨(v _).trans (k z),w z⟩⟩

end ThreeWeight.Unrestricted.Four
