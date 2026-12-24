module
public import Peer32Walk

/-! Walks with exactly n edges between different permutation classes. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

open Relation

variable {D E V : Space 32} {n : ℕ}

/-- Vertex number zero through vertex number n are used. -/
def Walk (n : ℕ) (D E : Space 32) : Prop :=
  ∃ f : ℕ → Space 32, f 0 = D ∧ f n = E ∧ ∀ i < n, Across (f i) (f (i+1))

theorem Walk.nil (D : Space 32) : Walk 0 D D :=
  ⟨fun _ => D,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Walk.zero (h : Walk 0 D E) : D = E := by
  obtain ⟨_,a,b,_⟩ := h
  exact a.symm.trans b

theorem Walk.flip (h : Walk n D E) : Walk n E D := by
  obtain ⟨f,a,b,s⟩ := h
  refine ⟨fun i => f (n-i),b,by simpa using a,?_⟩
  intro i hi
  have w := (s (n-(i+1)) (by omega)).flip
  simpa only [show n-(i+1)+1 = n-i by omega] using w

theorem Walk.split (h : Walk (n+1) D E) : ∃ U, Walk n D U ∧ Across U E := by
  obtain ⟨f,a,b,s⟩ := h
  refine ⟨f n,⟨f,a,rfl,fun i hi => s i (by omega)⟩,?_⟩
  rw [← b]
  exact s _ (by omega)

theorem Walk.start (h : Walk (n+1) D E) : ∃ U, Across D U ∧ Walk n U E := by
  obtain ⟨U,w,g⟩ := h.flip.split
  exact ⟨U,g.flip,w.flip⟩

theorem Walk.tail (h : Walk n D E) (s : Across E V) : Walk (n+1) D V := by
  obtain ⟨f,a,b,g⟩ := h
  refine ⟨fun i => if i = n+1 then V else f i,by simpa using a,by simp,?_⟩
  intro i hi
  dsimp only
  rw [ite_eq_right (by omega : i ≠ n+1)]
  by_cases eq : i = n
  · subst i
    simpa [b] using s
  · rw [ite_eq_right (by omega : i+1 ≠ n+1)]
    exact g i (by omega)

theorem Walk.head (h : Walk n D E) (s : Across V D) : Walk (n+1) V E :=
  (h.flip.tail s.flip).flip

theorem Walk.single (s : Across D E) : Walk 1 D E := (Walk.nil D).tail s

theorem Walk.map (h : Walk n D E) (p : P) : Walk n (acted D p) (acted E p) := by
  obtain ⟨f,a,b,s⟩ := h
  exact ⟨fun i => acted (f i) p,congrArg (acted · p) a,congrArg (acted · p) b,
    fun i hi => (s i hi).map p⟩

theorem Walk.reach (h : Walk n D E) : ReflTransGen Across D E := by
  induction n generalizing E with
  | zero => rw [h.zero]
  | succ n ih =>
    obtain ⟨U,w,s⟩ := h.split
    exact (ih w).tail s

theorem Walk.five {A B C F : Space 32} (s : Across D A) (t : Across A B)
    (u : Across B C) (v : Across C F) (w : Across F E) : Walk 5 D E :=
  ((((Walk.single s).tail t).tail u).tail v).tail w

end
end ThreeWeight.General.Peer32
