module
public import Min32RankTest
public import Min31Exception
public import Min31ProjectPad
import Mathlib.Tactic.NormNum

/-! Bounds for subcodes of the four classes. -/
@[expose] public section
namespace ThreeWeight.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

open LowDual

theorem allowed_sub {C D : Space 32} (h : D ≤ C) (hw : Allowed C) : Allowed D := by
  intro y hy
  have ne : Submodule.inclusion h y ≠ 0 := fun e =>
    hy (Submodule.inclusion_injective h (e.trans (map_zero _).symm))
  exact hw (Submodule.inclusion h y) ne

private theorem window (D : Space 32) (hw : Allowed D) (y : D) (hy : y ≠ 0) :
    12 ≤ wt y.val ∧ wt y.val ≤ 20 := by
  have := hw y hy
  omega

theorem all_light (D E : Space 32) (hw : Allowed D)
    (h : Submodule.span B {w | w ∈ D ∧ wt w = 12} ≤ E)
    (x) (hx : x ∈ D) (small : 2 * wt x < 32) : x ∈ E := by
  by_cases z : x = 0
  · rw [z]
    exact E.zero_mem
  have l : wt x = 12 ∨ wt x = 16 ∨ wt x = 20 :=
    hw ⟨x,hx⟩ (fun e => z (congrArg Subtype.val e))
  exact h (Submodule.subset_span (s:={w | w ∈ D ∧ wt w = 12}) ⟨hx,by omega⟩)

theorem mult_zero {C D : Space 32} (h : D ≤ C) (hz : 0 < zeros C) :
    0 < mult D 0 := by
  obtain ⟨i,hi⟩ := (zeros_pos_iff C).mp hz
  have v : coord D i = 0 := LinearMap.ext (fun x => hi (Submodule.inclusion h x))
  have card : 0 < (univ.filter fun j => coord D j = 0).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,v⟩⟩
  unfold mult
  omega

/-- A universal lower bound with no dimension-ten embedding. -/
theorem exception (D : Space 32) (hw : Allowed D)
    (rank : 6 ≤ Module.finrank B D) (gap : lowRank D + 2 ≤ Module.finrank B D) :
    Module.finrank B D = 6 ∧ lowRank D = 4 ∧ mult D 0 = 0 := by
  let E := Submodule.span B {w | w ∈ D ∧ wt w = 12}
  have h : E ≤ D := Submodule.span_le.mpr fun _ hx => hx.1
  exact two_loss_32 D E h (all_light D E hw le_rfl) (window D hw) rank gap

private theorem zero_floor (C D : Space 32) (hw : Allowed C) (hz : 0 < zeros C)
    (h : D ≤ C) (r : 6 ≤ Module.finrank B D) :
    Module.finrank B D ≤ lowRank D + 1 := by
  by_contra bad
  have eq := exception D (allowed_sub h hw) r (by omega)
  exact (mult_zero h hz).ne' eq.2.2

theorem six_floor (C D : Space 32) (hw : Allowed C) (h : D ≤ C)
    (r : Module.finrank B D = 6) : 4 ≤ lowRank D := by
  by_contra bad
  have eq := exception D (allowed_sub h hw) (by omega) (by omega)
  omega

theorem seven_floor (C D : Space 32) (hw : Allowed C) (h : D ≤ C)
    (r : Module.finrank B D = 7) : 6 ≤ lowRank D := by
  by_contra bad
  have eq := exception D (allowed_sub h hw) (by omega) (by omega)
  omega

theorem padded_floor (C D : Space 32) (hw : Allowed C) (hz : 0 < zeros C)
    (h : D ≤ C) (r : Module.finrank B D = 6) : 5 ≤ lowRank D := by
  have e := zero_floor C D hw hz h (by omega)
  omega
/-- One uniform sufficient condition in all four classes. The additional
zero column allows one more codimension before generation can fail. -/
theorem sufficient (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10)
    (D : Space 32) (h : D ≤ C) (high : 8 ≤ Module.finrank B D + zeros C) :
    Submodule.span B {w | w ∈ D ∧ wt w = 12} = D := by
  have hwD : Allowed D := allowed_sub h hw
  let S := Submodule.span B {w | w ∈ D ∧ wt w = 12}
  have le : S ≤ D := Submodule.span_le.mpr fun _ hx => hx.1
  have move : Submodule.span B (low D) ≤ S.comap D.subtype := by
    apply Submodule.span_le.mpr
    intro x hx
    exact all_light D S hwD le_rfl x.val x.property hx
  have upper (x : D) : 2*(wt x.val:ℤ) ≤ ((32:ℕ):ℤ)+8 := by
    by_cases e : x=0
    · subst x; norm_num [wt]
    have := hwD x e
    omega
  have sep : DistinctSums C :=
    (distinct_iff_pair C).mpr ((length32_pair_criterion C hw).mp hk)
  have key : Submodule.span B (low D) = ⊤ := by
    by_cases z : 0 < zeros C
    · have bound := zeros_le_one C hw hk
      have rank : Module.finrank B C ≤ Module.finrank B D + 3 := by omega
      apply span_below_of_codim C D h rank sep 8 upper
      have := mult_zero h z
      norm_num
      omega
    · have rank : Module.finrank B C ≤ Module.finrank B D + 2 := by omega
      apply span_below_of_codim C D h rank sep 8 upper
      have : 0 ≤ mult D 0 := by unfold mult; omega
      norm_num
      omega
  rw [key] at move
  exact le_antisymm le fun w hw => move (Submodule.mem_top (x:=(⟨w,hw⟩ : D)))

theorem rank_at (D : Space 32)
    (eq : Submodule.span B {w | w ∈ D ∧ wt w = 12} = D) :
    lowRank D = Module.finrank B D := congrArg (fun V : Space 32 => Module.finrank B V) eq

end
end ThreeWeight.General.Min32
