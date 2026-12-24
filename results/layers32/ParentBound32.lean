module
public import Four32
public import Residue19Moment
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.NormNum

/-! The quartic bound at length 32, and a rank restriction step that
does not assume the all-ones word to start with. -/
@[expose] public section
namespace ThreeWeight.General.Parent32
open Sharp32 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def score (w : ℕ) : ℤ :=
  let F := (32 : ℤ) - 2 * w
  F * (F + 32) * (F^2 - 64)

theorem table : ∀ w : Fin 33, 12 ≤ w.val → w.val ≠ 17 → w.val ≠ 18 → w.val ≠ 19 →
    score w.val ≤ 0 ∧ (score w.val = 0 →
      w.val = 12 ∨ w.val = 16 ∨ w.val = 20 ∨ w.val = 32) := by
  decide +kernel

theorem full_word (w : Fin 32 → ZMod 2) (h : wt w = 32) : w = ones := by
  have hh := wt_flip w
  have hz : wt (w + ones) = 0 := by omega
  funext i
  have z : (w + ones) i = 0 := by
    by_contra e
    have : 0 < wt (w + ones) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    omega
  exact (Class32.sumzero _ _).mp z

theorem from_score (D : Space 32) [Fintype D]
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11)
    (ex : ∀ x : D, wt x.val ≠ 17 ∧ wt x.val ≠ 18 ∧ wt x.val ≠ 19)
    (bound : (Fintype.card D : ℤ) * 960 ≤ ∑ x : D, score (wt x.val)) :
    ExtendedAllowed D := by
  have card : (Fintype.card D : ℤ) = 2048 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,hk]
    decide
  have row (x : D) (ne : x ≠ 0) := table ⟨wt x.val,by
    have := wt_flip x.val
    omega⟩ (hd x ne) (ex x).1 (ex x).2.1 (ex x).2.2
  let vmax (x : D) : ℤ := if x = 0 then 1966080 else 0
  have high (x : D) (_ : x ∈ univ) : score (wt x.val) ≤ vmax x := by
    by_cases hx : x = 0
    · subst x
      norm_num [vmax,wt,score]
    simp only [vmax,ite_eq_right hx]
    exact (row x hx).1
  have eq : ∑ x : D, score (wt x.val) = ∑ x : D, vmax x := by
    apply le_antisymm (sum_le_sum high)
    rw [card] at bound
    simpa [vmax] using bound
  have three : ∀ x : D, x ≠ 0 → x.val ≠ ones →
      wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20 := by
    intro x hx hn
    have hz := (sum_eq_sum_iff_of_le high).mp eq x (mem_univ x)
    simp only [vmax,ite_eq_right hx] at hz
    rcases (row x hx).2 hz with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact (hn (full_word _ h)).elim
  refine ⟨?_,three⟩
  by_contra hn
  have := length32 D fun x hx => three x hx (fun e => hn (e ▸ x.property))
  omega

def Distance (D : Space 32) : Prop := ∀ x : D, x ≠ 0 → 12 ≤ wt x.val

theorem distance (D : Space 32) (he : ExtendedAllowed D) : Distance D := by
  intro x hx
  by_cases e : x.val = ones
  · rw [e,wt_ones]; decide
  rcases he.2 x hx e with h|h|h <;> omega

theorem restrict {n k : ℕ} (D : Space n) (hk : k ≤ Module.finrank (ZMod 2) D) :
    ∃ E : Space n, E ≤ D ∧ Module.finrank (ZMod 2) E = k := by
  obtain ⟨v,h⟩ := exists_linearIndependent_of_le_finrank hk
  let f := fun i : Fin k => (v i).val
  have hf : LinearIndependent (ZMod 2) f := h.map' D.subtype (LinearMap.ker_eq_bot.mpr D.subtype_injective)
  refine ⟨Submodule.span (ZMod 2) (Set.range f),Submodule.span_le.mpr ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (v i).property
  · rw [finrank_span_eq_card hf, Fintype.card_fin]

theorem from_gaps (D : Space 32) (hd : Distance D)
    (hk : Module.finrank (ZMod 2) D = 11)
    (ex : ∀ x : D, wt x.val ≠ 17 ∧ wt x.val ≠ 18 ∧ wt x.val ≠ 19) :
    ExtendedAllowed D := by
  let : Fintype D := Fintype.ofFinite D
  exact from_score D hd hk ex (Short19.central D)

theorem upper_from (bridge : ∀ D : Space 32, Distance D →
    Module.finrank (ZMod 2) D = 11 → ExtendedAllowed D)
    (D : Space 32) (hd : Distance D) : Module.finrank (ZMod 2) D ≤ 11 := by
  by_contra! big
  have cut : ∃ E : Space 32, E ≤ D ∧ ones ∉ E ∧ 11 ≤ Module.finrank (ZMod 2) E := by
    by_cases h : ones ∈ D
    · let E := graph D (coordinate D 0)
      have he : IsComplement D E := coordinate_complement D h 0
      refine ⟨E,he.le,he.avoids,?_⟩
      rw [← he.2, extension_finrank E he.avoids] at big
      omega
    exact ⟨D,le_rfl,h,by omega⟩
  obtain ⟨E,he,hne,hk⟩ := cut
  obtain ⟨C,hc,hr⟩ := restrict E hk
  apply hne
  apply hc
  refine (bridge C ?_ hr).1
  intro x hx
  apply hd ⟨x.val,he (hc x.property)⟩
  intro e
  exact hx (Subtype.ext (congrArg (fun y : D => y.val) e))

end
end ThreeWeight.General.Parent32
