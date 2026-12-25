module
public import Min31Project
public import Pad31Basic
public import Force31

/-! Pair separation on a zero-padded optimal length-31 code. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
open Finset
open scoped Classical
noncomputable section

/-- The cardinality formulation and the pointwise formulation use the
same unordered pairs, represented by positions in strict increasing order. -/
theorem distinct_iff_pair {n : ℕ} (C : Space n) :
    DistinctSums C ↔ PairSumsDistinct C := by
  constructor
  · intro sep i j k l ij kl eq
    let a := coord C i + coord C j
    have e : coord C k + coord C l = a := LinearMap.ext (fun x => (eq x).symm)
    have r : (i,j) = (k,l) := Finset.card_le_one.mp (sep a) _
      (mem_filter.mpr ⟨mem_univ _,ij,rfl⟩) _ (mem_filter.mpr ⟨mem_univ _,kl,e⟩)
    exact ⟨congrArg Prod.fst r,congrArg Prod.snd r⟩
  · intro sep a
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨ip,ep⟩ := (mem_filter.mp hp).2
    obtain ⟨iq,eq⟩ := (mem_filter.mp hq).2
    have d := sep _ _ _ _ ip iq (fun x => LinearMap.congr_fun (ep.trans eq.symm) x)
    exact Prod.ext d.1 d.2

/-- Every optimal binary code of length 31 has distinct pair sums after
adding one zero coordinate. Only distance and dimension are assumed. -/
theorem distinct_pad31 (D : Space 31) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 10) : DistinctSums (Pad31.pad D) := by
  have allowed := (Pad31.allowed_pad D).mpr (Base31.forced D hd hk)
  exact (distinct_iff_pair _).mpr ((length32_pair_criterion _ allowed).mp
    ((Pad31.finrank_pad D).trans hk))

end
end ThreeWeight.General.LowDual
