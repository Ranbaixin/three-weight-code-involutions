module
public import Rebuild32Two
public import Rebuild32Diagram

/-! The number of four-sets contained in exactly two minimum words
depends only on the unmarked family of minimum supports. -/
@[expose] public section
namespace ThreeWeight.General.Rebuild32.Q2
open Finset Sep32 Sharp32 Mass32
open Odd32 (I idx)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192


/-- The predicate counts words, not pairs of coordinates or ordered pairs of words. -/
def incidence (C : Space 32) (s : Finset I) : Prop :=
  ExactlyTwo (fun w => w ∈ low C ∧ ∀ i ∈ s, w i ≠ 0)

def statistic (C : Space 32) :=
  ((powersetCard 4 (univ : Finset I)).filter (incidence C)).card

theorem two_image {α β : Type} {P : α → Prop} {Q : β → Prop} (f : α → β)
    (forward : ∀ x, P x → Q (f x))
    (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (surj : ∀ y, Q y → ∃ x, P x ∧ f x = y)
    (h : ExactlyTwo P) : ExactlyTwo Q := by
  obtain ⟨i,j,n,g⟩ := h
  have pi := (g i).mpr (Or.inl rfl)
  have pj := (g j).mpr (Or.inr rfl)
  refine ⟨f i,f j,fun a => n (inj _ _ pi pj a),fun y => ?_⟩
  constructor
  · intro b
    obtain ⟨x,hx,rfl⟩ := surj _ b
    exact ((g x).mp hx).imp (congrArg f) (congrArg f)
  rintro (rfl|rfl)
  · exact forward _ pi
  exact forward _ pj

theorem two_congr {α β : Type} {P : α → Prop} {Q : β → Prop} (f : α ≃ β)
    (e : ∀ x, P x ↔ Q (f x)) : ExactlyTwo P ↔ ExactlyTwo Q := by
  constructor
  · apply two_image f (fun x => (e x).mp) (fun _ _ _ _ h => f.injective h)
    exact fun y h => ⟨f.symm y,(e _).mpr (by simpa using h),f.apply_symm_apply y⟩
  apply two_image f.symm
    (fun y h => (e _).mpr (by simpa using h)) (fun _ _ _ _ h => f.symm.injective h)
  exact fun x h => ⟨f x,(e _).mp h,f.symm_apply_apply x⟩

theorem incidence_align {C E : Space 32} (p : Sep32.P)
    (a : ∀ w : W, w ∈ low C ↔ pull p w ∈ low E) (s : Finset I) :
    incidence C (s.image p) ↔ incidence E s := by
  apply two_congr (pull p).toEquiv
  intro w
  refine and_congr (a w) ⟨?_,?_⟩
  · exact fun t j hj => t (p j) (mem_image_of_mem p hj)
  intro t j hj
  obtain ⟨i,b,rfl⟩ := mem_image.mp hj
  exact t i b

private theorem mono {C E : Space 32} (e : Diagram C E) : statistic E ≤ statistic C := by
  obtain ⟨p,hp⟩ := e
  unfold statistic
  apply card_le_card_of_injOn (fun s => s.image p)
  · intro s hs
    obtain ⟨h4,b⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,(incidence_align p hp s).mpr b⟩
    rw [card_image_of_injective _ p.injective]
    exact (mem_powersetCard.mp h4).2
  intro s _ t _ h
  ext i
  have a : p i ∈ s.image p ↔ p i ∈ t.image p := iff_of_eq (congrArg (p i ∈ ·) h)
  simpa using a

theorem invariant {C E : Space 32} (h : Diagram C E) : statistic C = statistic E :=
  le_antisymm (mono h.symm) (mono h)

end
end ThreeWeight.General.Rebuild32.Q2
