module
public import CloseRoute
public import SliceRoute
public import SliceShape

/-! The plane branch can now assume an explicit decomposition of one
six-dimensional slice into two punctured affine three-flats. The
two cover statements remain mathematical hypotheses. -/
@[expose] public section
namespace ThreeWeight.Unrestricted
open scoped Classical

theorem SliceData.shape {g : V → ℤ} {u x : V} {a b l : Frequency}
    (d : SliceData g u a b l x) : SmallCubic.Shape (Slice.sub a b l x g) :=
  d.2.2.1.shape (SmallCubic.sep_subgroup _)

def ClassifyShape : Prop :=
  ∀ (g : V → ℤ) (A : Generator), Spectrum g → Lift g A → ∀ u a b l x,
    Marked g u 128 → PlaneData g u a b → pairs A a + pairs A b + pairs A (a+b) = 1 →
    SliceData g u a b l x → SmallCubic.Shape (Slice.sub a b l x g) → Covered g

theorem ClassifyShape.plane (cover : ClassifyShape) : ClassifyPlane := by
  apply ClassifySlice.plane
  intro g A s h u a b l x m p n d
  exact cover g A s h u a b l x m p n d d.shape

theorem nine_reduced (hp : ClassifyShape) (hf : ClassifyFour) :
    ¬∃ C : Code, Module.finrank (ZMod 2) C = 9 ∧ Projective C ∧ AllowedWeights C :=
  nine_of_classes hp.plane hf

theorem maximum_reduced (hp : ClassifyShape) (hf : ClassifyFour) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  maximum_of_classes hp.plane hf

theorem three_reduced (hp : ClassifyShape) (hf : ClassifyFour) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  three_of_classes hp.plane hf

end ThreeWeight.Unrestricted
