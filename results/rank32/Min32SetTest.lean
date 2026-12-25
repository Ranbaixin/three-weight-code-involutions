module
public import Min32RankRealize
public import Min32SetRestrict
import all Min32RankRealize
import all Min31Witness

/-! A five-dimensional seed and its restrictions. -/
@[expose] public section
namespace ThreeWeight.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- Joint attainability of a dimension and the rank of its minimum-word span. -/
def HasRanks (C : Space 32) (k r : ℕ) : Prop :=
  ∃ D : Space 32, D ≤ C ∧ Module.finrank B D = k ∧ lowRank D = r

theorem descend {C : Space 32} {k r : ℕ} (h : HasRanks C k r)
    (d t : ℕ) (ht : t ≤ r) (td : t ≤ d) (loss : d + r ≤ k + t) : HasRanks C d t := by
  obtain ⟨D,e,s,a⟩ := h
  let S := {w : Output | w ∈ D ∧ wt w = 12}
  change Module.finrank B (Submodule.span B S) = r at a
  obtain ⟨E,p,q,i⟩ := LowDual.restrict_rank B S D (fun _ h => h.1) t (d-t)
    (by rw [a];exact ht) (by rw [a,s];omega)
  refine ⟨E,p.trans e,q.trans (Nat.add_sub_of_le td),?_⟩
  have eq : S ∩ (E : Set Output) = {w | w ∈ E ∧ wt w = 12} := by
    ext w
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨p h.1,h.2⟩,h.1⟩⟩
  rw [eq] at i
  exact i

namespace Seeds

abbrev Core (r : ℕ) := {i : Fin 32 // i.val < 2^r}

structure Checked (D : Space 32) (r z : ℕ) : Prop where
  rank : r = 1 ∨ r = 2 ∨ r = 3
  add : addTable z
  inside : ∀ i : Fin 32, digits (load z i) ∈ D
  zero : ∀ i : Fin 32, pop (load z i) = 0 ↔ i = 0
  low : ∀ i : Fin 32, pop (load z i) = 12 ↔ i ≠ 0 ∧ i.val < 2^r

open Min31.Witness (rangeCode)

theorem realize {D C : Space 32} {r z : ℕ} (h : Checked D r z) (equiv : Equivalent D C) :
    HasRanks C 5 r := by
  obtain ⟨p,hp⟩ := equiv
  let f (i : Fin 32) := pull p (digits (load z i))
  have ht (i : Fin 32) : wt (f i) = pop (load z i) :=
    (pull_weight p _).trans (pop_eq _).symm
  have sum (a b : Fin 32) : f (Odd32.join a b) = f a + f b := by
    unfold f
    rw [digits_add h.add, map_add]
  have inj : Function.Injective f := by
    intro a b eq
    apply (by decide +kernel : ∀ i j : Fin 32, Odd32.join i j = 0 → i=j) a b
    apply (h.zero _).mp
    rw [← ht,sum,eq,Class32.cancelFun]
    simp [wt]
  let g (i : Core r) := f i.val
  have add (a b : Fin 32) : ∃ c, f c = f a + f b := ⟨Odd32.join a b,sum a b⟩
  have closed : ∀ a b : Fin 32, a.val < 2^r → b.val < 2^r → (Odd32.join a b).val < 2^r := by
    rcases h.rank with e|e|e <;> subst r <;> decide +kernel
  have small (a b : Core r) : ∃ c, g c = g a + g b :=
    ⟨⟨Odd32.join a.val b.val,closed _ _ a.property b.property⟩,sum a.val b.val⟩
  let oz : Core r := ⟨0, Nat.two_pow_pos _⟩
  have count : Nat.card (Core r) = 2^r := by
    rw [Nat.card_eq_fintype_card]
    rcases h.rank with e|e|e <;> subst r <;> decide +kernel
  let E := rangeCode f 0 add
  let R := rangeCode g oz small
  have d5 : Module.finrank B E = 5 :=
    Test.dim_range f 0 add inj _ (by rw [Nat.card_eq_fintype_card]; decide)
  have dr : Module.finrank B R = r :=
    Test.dim_range g oz small (fun _ _ e => Subtype.ext (inj e)) _ count
  refine ⟨E,?_,d5,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact (hp _).mp (h.inside a)
  · have eq : Submodule.span B {w | w ∈ E ∧ wt w = 12} = R := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨⟨i,rfl⟩,hw⟩
        have hi := (h.low i).mp ((ht _).symm.trans hw)
        exact ⟨⟨i,hi.2⟩,rfl⟩
      · rintro _ ⟨i,rfl⟩
        by_cases zero : i.val = 0
        · have ozero : f 0 = 0 := by
            have q := sum 0 0
            rw [Class32.cancelFun] at q
            exact q
          unfold g
          rw [zero,ozero]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨⟨i.val,rfl⟩,
            (ht i.val).trans ((h.low i.val).mpr ⟨zero,i.property⟩)⟩
    exact (congrArg (fun R : Space 32 => Module.finrank B R) eq).trans dr

end Seeds


end
end ThreeWeight.General.Min32
