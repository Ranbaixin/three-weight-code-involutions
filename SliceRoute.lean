module
public import Slices

/-! The 14 positive signs in a distinguished six-dimensional slice
and its 14 large correlations are necessary for the plane case. -/
@[expose] public section
namespace ThreeWeight.Unrestricted
open Finset Bias Slice
open scoped Classical
set_option maxHeartbeats 1500000

def SliceData (g : V → ℤ) (u : V) (a b l : Frequency) (x : V) :=
  l u = 1 ∧ ¬(a x = 0 ∧ b x = 0) ∧
  SmallCubic (sub a b l x g) ∧
  plus (sub a b l x g) = 14 ∧
  (∀ v, v ≠ 0 → ac (sub a b l x g) v = 16 ∨ ac (sub a b l x g) v = 32) ∧
  (univ.filter fun v => ac (sub a b l x g) v = 32).card = 14 ∧
  (∀ y, ¬(a y = 0 ∧ b y = 0) → ¬(a y = a x ∧ b y = b x) →
    plus (sub a b l y g) = 18)

private theorem choose_index {g : V → ℤ} {u : V} {a b : Frequency} (p : PlaneData g u a b) :
    ∃ x, ¬(a x = 0 ∧ b x = 0) ∧
      ∀ i j : Slice.Bit, ¬(i = 0 ∧ j = 0) →
      (-184 + bitSign i * transform g a + bitSign j * transform g b +
        bitSign (i+j) * transform g (a+b) = if i = a x ∧ j = b x then -288 else -224) := by
  rcases p.2.2.2.2 with ⟨r,t,w⟩|⟨r,t,w⟩|⟨r,t,w⟩
  · obtain ⟨x,h,k⟩ := p.1 0 1
    refine ⟨x,by simp [k],?_⟩
    rw [r,t,w,h,k]
    decide +kernel
  · obtain ⟨x,h,k⟩ := p.1 1 0
    refine ⟨x,by simp [h],?_⟩
    rw [r,t,w,h,k]
    decide +kernel
  obtain ⟨x,h,k⟩ := p.1 1 1
  refine ⟨x,by simp [h],?_⟩
  rw [r,t,w,h,k]
  decide +kernel

theorem Spectrum.marked_slice {g : V → ℤ} (s : Spectrum g) {u : V} {a b : Frequency}
    (m : Marked g u 128) (p : PlaneData g u a b) : ∃ l x, SliceData g u a b l x := by
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! z
    exact m.1 (funext z)
  let l : Frequency := LinearMap.proj j
  have lu : l u = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hj
  obtain ⟨x,nx,offset⟩ := choose_index p
  have z := Slice.size p lu
  have cube : SmallCubic (sub a b l x g) := by
    refine ⟨z,?_,fun _ => s.pm _,restricted s _ _ _ _,?_⟩
    · intro v
      apply Subtype.ext
      funext i
      exact (by decide : ∀ c : ZMod 2, c+c = 0) (v.val i)
    have k := Slice.total s p lu nx
    rw [offset _ _ nx,ite_eq_left ⟨rfl,rfl⟩] at k
    omega
  refine ⟨l,x,lu,nx,cube,cube.fourteen,fun _ => cube.profile,cube.count_high,?_⟩
  intro y ny neq
  have k := Slice.total s p lu ny
  rw [offset _ _ ny,ite_eq_right neq] at k
  have pm : IsSign (sub a b l y g) := fun _ => s.pm _
  have eq := pm.total
  rw [z] at eq
  omega

def ClassifySlice : Prop :=
  ∀ (g : V → ℤ) (A : Generator), Spectrum g → Lift g A → ∀ u a b l x,
    Marked g u 128 → PlaneData g u a b → pairs A a + pairs A b + pairs A (a+b) = 1 →
    SliceData g u a b l x → Covered g

theorem ClassifySlice.plane (cover : ClassifySlice) : ClassifyPlane := by
  intro g A s h u a b m p n
  obtain ⟨l,x,t⟩ := s.marked_slice m p
  exact cover g A s h u a b l x m p n t

end ThreeWeight.Unrestricted
