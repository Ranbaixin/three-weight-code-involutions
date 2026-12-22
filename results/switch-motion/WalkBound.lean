module
public import SwitchBound

/-! Differences of walk counts as certificates for support lower bounds. -/
@[expose] public section
namespace DiscreteTheory.Motion
open scoped Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

def walk (A : G → ℤ) : ℕ → G → ℤ
  | 0 => fun v => if v = 0 then 1 else 0
  | r+1 => fun v => ∑ w, A w * walk A r (w + v)

def disc (A : G → ℤ) (r : ℕ) (u : G) : Finset G :=
  Finset.univ.filter fun v => walk A r (v+u) ≠ walk A r v

variable (two : ∀ x : G, x+x=0)
include two

lemma extend_walk (A B : G → ℤ) (x y : G) :
    (∑ w, A w * B (w + (x+y))) = ∑ z, A (x+z) * B (z+y) := by
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun w => A w * B (w+(x+y)))]
  apply Finset.sum_congr rfl
  intro z _
  change A (x+z) * B (x+z+(x+y)) = _
  rw [add_add_add_comm x z x y,two,zero_add]

omit [Fintype G] in
lemma same_zero (x y : G) : x+y = 0 ↔ x = y :=
  ⟨fun h => add_right_cancel (h.trans (two y).symm), fun h => h.symm ▸ two y⟩

theorem walk_invariant (A : G → ℤ) (π : G → G) (good : Preserves A π)
    (r : ℕ) (x y : G) : walk A r (π x + π y) = walk A r (x+y) := by
  induction r generalizing x y with
  | zero => simp only [walk,same_zero two,good.1.1.eq_iff]
  | succ r ih =>
    change (∑ w, A w * walk A r (w + (π x+π y))) = ∑ w, A w * walk A r (w + (x+y))
    rw [extend_walk two A (walk A r) (π x) (π y),extend_walk two A (walk A r) x y]
    symm
    apply Fintype.sum_equiv (Equiv.ofBijective π good.1)
    intro z
    change _ = A (π x + π z) * walk A r (π z + π y)
    rw [good.2,ih]

theorem forced (A : G → ℤ) {π : G → G} (good : Preserves A π)
    (r : ℕ) (x : G) :
    (disc A r (π x + x)).map (Equiv.addLeft x).toEmbedding ⊆ moved π := by
  intro y hy
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  change π (x+v) ≠ x+v
  intro fix
  have same := walk_invariant two A π good r x (x+v)
  rw [fix,← add_assoc,← add_assoc,two,zero_add,add_comm (π x + x)] at same
  exact (Finset.mem_filter.mp hv).2 same

theorem lower (A : G → ℤ) (r t : ℕ) (sep : ∀ u : G, u ≠ 0 → t ≤ (disc A r u).card)
    (π : G → G) (good : Preserves A π) (live : ∃ x, π x ≠ x) :
    t ≤ (moved π).card := by
  obtain ⟨x,hx⟩ := live
  have le := Finset.card_le_card (forced two A good r x)
  rw [Finset.card_map] at le
  exact (sep _ (mt (same_zero two _ _).mp hx)).trans le

end
end DiscreteTheory.Motion
