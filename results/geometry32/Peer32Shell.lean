module
public import Peer32Seven
public import Peer32Arcs

/-! From fixed lengths of walks to exact distances. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

variable {D E : Space 32} {n k : ℕ}

/-- Minimum number of edges, independent of the chosen walk. -/
def Shell (n : ℕ) (D E : Space 32) : Prop :=
  Walk n D E ∧ ∀ k, Walk k D E → n ≤ k

def visits (n : ℕ) (D : Space 32) :=
  Nat.card {E : Space 32 // Walk n D E}

def shellCount (n : ℕ) (D : Space 32) :=
  Nat.card {E : Space 32 // Shell n D E}

theorem Walk.through (f : Equiv.Perm (Space 32))
    (hf : ∀ X Y, Across X Y ↔ Across (f X) (f Y)) :
    Walk n D E ↔ Walk n (f D) (f E) := by
  constructor
  · rintro ⟨g,a,b,w⟩
    exact ⟨fun i => f (g i),congrArg f a,congrArg f b,fun i hi => (hf _ _).mp (w i hi)⟩
  · rintro ⟨g,a,b,w⟩
    refine ⟨fun i => f.symm (g i),by simp [a],by simp [b],fun i hi => ?_⟩
    apply (hf _ _).mpr
    simpa only [Equiv.apply_symm_apply] using w i hi

theorem uniform (d : Optimal D) (n : ℕ) :
    shellCount n D = shellCount n D3 := by
  obtain ⟨f,e,h⟩ := homogeneous D D3 d opt3
  refine Nat.card_congr (Equiv.subtypeEquiv f (fun E => ?_))
  rw [← e]
  exact and_congr (Walk.through f h)
    (forall_congr' (fun _ => imp_congr (Walk.through f h) Iff.rfl))

theorem by_parts {p q r : Space 32 → Prop}
    (a : ∀ E, p E → q E)
    (b : ∀ E, r E ↔ q E ∧ ¬ p E) :
    Nat.card {E // p E} + Nat.card {E // r E} = Nat.card {E // q E} := by
  let : Finite (Space 32) := Hyper32.finite_spaces
  have t := Nat.card_congr (Equiv.sumCompl (fun x : {E // q E} => p x.val))
  rw [Nat.card_sum] at t
  have u : Nat.card {x : {E // q E} // p x.val} = Nat.card {E // p E} :=
    Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter q p).trans
      (Equiv.subtypeEquivRight (fun E => and_iff_right_of_imp (a E))))
  have v : Nat.card {x : {E // q E} // ¬ p x.val} = Nat.card {E // r E} :=
    Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter q (fun E => ¬ p E)).trans
      (Equiv.subtypeEquivRight (fun E => (b E).symm)))
  rwa [u,v] at t

theorem Walk.pad (w : Walk k D3 E) (hk : k ≤ n) (eq : k % 2 = n % 2) : Walk n D3 E := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : k = n
    · exact e ▸ w
    have u : k ≤ n - 2 := by omega
    have w' := ih (n-2) (by omega) u (by omega)
    obtain ⟨G,a,_⟩ := alternative D3 opt3
    have m := (w'.head a.flip).head a
    rwa [show n - 2 + 1 + 1 = n from by omega] at m

theorem refine_shell (n : ℕ) (E : Space 32) :
    Shell (n+2) D3 E ↔ Walk (n+2) D3 E ∧ ¬ Walk n D3 E := by
  constructor
  · rintro ⟨h,g⟩
    exact ⟨h,fun w => by have := g n w; omega⟩
  rintro ⟨h,g⟩
  refine ⟨h,fun k w => ?_⟩
  have a : k % 2 = (n+2) % 2 := by
    rcases parity w with x|x <;> rcases parity h with y|y
    · exact x.1.trans y.1.symm
    · exact (inequivalent (x.2.symm.trans y.2)).elim
    · exact (inequivalent (y.2.symm.trans x.2)).elim
    · exact x.1.trans y.1.symm
  by_contra! lt
  exact g (w.pad (by omega) (by omega))

theorem layer_sub (n : ℕ) :
    visits n D3 + shellCount (n+2) D3 = visits (n+2) D3 :=
  by_parts (fun _ w => Walk.pad w (by omega) (by omega)) (refine_shell n)

theorem initial_one : shellCount 1 D3 = visits 1 D3 := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun E => ⟨And.left,fun w => ⟨w,?_⟩⟩)
  rintro (_|k) h
  · have r := (parity w).resolve_left (by rintro ⟨u,_⟩; contradiction)
    rw [← h.zero] at r
    exact (inequivalent r.2).elim
  · omega

theorem unique_centre : visits 0 D3 = 1 := by
  rw [visits,Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Subtype.ext (x.property.zero.symm.trans y.property.zero)⟩,
    ⟨⟨D3,Walk.nil D3⟩⟩⟩

theorem initial_zero : shellCount 0 D3 = 1 :=
  (Nat.card_congr (Equiv.subtypeEquivRight (fun E => show Shell 0 D3 E ↔ Walk 0 D3 E from
    ⟨And.left,fun w => ⟨w,fun k _ => Nat.zero_le k⟩⟩))).trans unique_centre


end
end ThreeWeight.General.Peer32
