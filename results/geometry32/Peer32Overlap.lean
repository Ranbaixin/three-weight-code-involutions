module
public import Peer32NearSmall
public import Peer32NearA3R0

/-! Common neighbours of two parents at distance two. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Sep32 Sharp32 Hyper32
noncomputable section

def overlap (D E : Space 32) :=
  Nat.card {K : Space 32 // Across D K ∧ Across E K}

namespace Layer
open Metric
open Group32 (I)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem one_step : Exact 1 stage1 1 := by
  have e : Exact 0 stage0 1 :=
    begin_at _ (area0_0_1.1 0 le_rfl (by decide +kernel)).1 (by decide +kernel)
  exact e.succ area0_0_1 area1_0_1 done0_0_1

theorem repeats : image 3 (cell stage3 6) = image 1 (cell stage1 0) := by
  have v := (area3_0_54.1 6 (by decide) (by decide)).1
  have w := (area1_0_1.1 0 (by decide) (by decide)).1
  have eq : lift 3 (cell stage3 6) = lift 1 (cell stage1 0) := by
    apply Equiv.Perm.ext
    intro x
    rw [← v.eval,← w.eval]
    exact (by decide +kernel :
      ∀ u : I, model (cell stage3 6) u = model (cell stage1 0) u) x
  unfold image point
  rw [eq]
  rfl

variable {i k line : ℕ} {E : Space 32}

theorem back_to_first : Across D3 E ↔ E ∈ image 3 (cell stage3 6) := by
  rw [repeats]
  constructor
  · intro g
    obtain ⟨i,_,l,r⟩ := (one_step E).mp (Walk.single g)
    have t : i = 0 := by omega
    subst i; exact r
  · intro g
    obtain ⟨U,p,t⟩ := ((one_step E).mpr ⟨0,le_rfl,by decide,g⟩).split
    exact p.zero.symm ▸ t

theorem neighbour_key (hi : i < 54) (e : E ∈ image 3 (cell stage3 i)) :
    Across D3 E ↔ i = 6 := by
  rw [back_to_first]
  refine ⟨fun g => ?_,fun eq => eq ▸ e⟩
  obtain ⟨_,_,u⟩ := member.mp e
  obtain ⟨_,_,v⟩ := member.mp g
  have j := label_invariant (area3_0_54.1 i (Nat.zero_le _) hi).1
    (area3_0_54.1 6 (by decide) (by decide)).1 (u.trans v.symm)
  have b : ∀ r : Fin 54, key (cell stage3 r.val) = key (cell stage3 6) → r.val = 6 := by
    decide +kernel
  exact b ⟨i,hi⟩ j

theorem rotation_iff (v : Valid 2 k) (g : ClosedRow 2 k stage3 54 line)
    (a : X) (b : Y) (r : X) :
    Across D3 (visit true (advance false (lift 2 k * h a b) r)) ↔ index (cert line r) = 6 := by
  let j := cert line r
  have step := transition v (area3_0_54.1 (index j) (Nat.zero_le _) (g r).1).1 (g r)
  apply neighbour_key (g r).1
  let q := h (rightScale j) (rightFrob j)
  have part : ∃ c d, h c d = q⁻¹ * h a b := by
    unfold q
    rw [h_inv,h_mul]
    exact ⟨_,_,rfl⟩
  obtain ⟨c,d,cd⟩ := part
  refine member.mpr ⟨c,d,?_⟩
  change h _ _ * advance false (lift 2 k) r * q = lift 3 (cell stage3 (index _)) at step
  rw [point,← step,cd,← mul_assoc _ q⁻¹,mul_inv_cancel_right,mul_assoc,lift_drop]
  rw [advance,advance,mul_assoc,mul_assoc]
  rfl

def hits (line : ℕ) := Finset.univ.filter (fun r : X => index (cert line r) = 6)

theorem hit_count (v : Valid 2 k) (g : ClosedRow 2 k stage3 54 line)
    (e : E ∈ image 2 k) : overlap D3 E = (hits line).card := by
  obtain ⟨a,b,rfl⟩ := member.mp e
  let p := lift 2 k * h a b
  let T := {K : Space 32 // Across D3 K ∧ Across (visit false p) K}
  have iff (r : X) : Across D3 (visit true (advance false p r)) ↔ r ∈ hits line := by
    simpa only [hits,Finset.mem_filter,Finset.mem_univ,true_and] using rotation_iff v g a b r
  let f : ↥(hits line) → T := fun r =>
    ⟨_,(iff _).mpr r.property,edge false p r.val⟩
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (advance_inj false p (congrArg Subtype.val h))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨r,e⟩ := neighbours y.property.2
    have h : Across D3 (visit true (advance false p r)) := e ▸ y.property.1
    exact ⟨⟨r,(iff _).mp h⟩,Subtype.ext e.symm⟩
  have c := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at c
  exact c.symm

end Layer
end
end ThreeWeight.General.Peer32
