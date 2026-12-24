module
public import Rebuild32Span
public import Rebuild32Flags
public import Rebuild32AcrossMeet

/-! The minimum supports determine an even subspace. Adding the all-ones
word to it places the ambiguity inside a single hyperplane. -/
@[expose] public section
namespace ThreeWeight.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open Mass32 Deep32 Peer32
variable {C E U V : Space 32} {i j : Fin 32} {p : P}


abbrev EvenPart (C : Space 32) := Submodule.span B (low C)
def closure (C : Space 32) := extension (EvenPart C)
def lift (C : Space 32) (i : Fin 32) := extension (C.map (clear i))

theorem opt (c : Family C) (a : uncovered C i) : Optimal (lift C i) := by
  have g := extension_spec _ (allowed_clear C c.1 c.2.1 i a) ((rank_clear C c.1 i).trans c.2.1)
  exact ⟨extended_far _ g.1,g.2⟩

theorem clear_at {w : W} (z : w i = 0) : clear i w = w := by
  ext t
  by_cases h : t = i
  · rw [h,clear_self,z]
  exact clear_other h w

theorem extension_at {U : Space 32} (z : ∀ x : U, x.val i = 0) {w : W} (u : w i = 0) :
    w ∈ extension U ↔ w ∈ U := by
  refine ⟨fun h => ?_,fun h => le_extension _ h⟩
  obtain ⟨x,r,rfl⟩ := (mem_extension_iff _ _).mp h
  change x.val i + r * 1 = 0 at u
  rw [z,mul_one,zero_add] at u
  rw [u,zero_smul,add_zero]
  exact x.property

theorem in_closure (c : Family C) (a : uncovered C i) {w : W} (z : w i = 0) :
    w ∈ closure C ↔ w ∈ C := by
  have b : ∀ x : EvenPart C, x.val i = 0 :=
    fun x => ((span_low_at C c i a x.val).mp x.property).2
  exact (extension_at b z).trans ((span_low_at C c i a w).trans (and_iff_left z))

theorem closure_le (c : Family C) (a : uncovered C i) : closure C ≤ lift C i := by
  apply sup_le_sup_right
  intro w hw
  obtain ⟨b,z⟩ := (span_low_at C c i a w).mp hw
  exact ⟨w,b,clear_at z⟩

theorem closure_rank (c : Family C) (a : uncovered C i) (n : ¬ ZeroCol C) :
    Module.finrank B (closure C) = 10 := by
  have b : ones ∉ EvenPart C := by
    intro h
    have z := ((span_low_at C c i a ones).mp h).2
    exact one_ne_zero z
  exact (extension_finrank _ b).trans (by rw [EvenPart,finrank_span_low_nozero _ c n])

theorem closure_cut (c : Family C) (a : uncovered C i) (n : ¬ ZeroCol C) :
    Hyper32.Member (lift C i) (closure C) :=
  ⟨closure_le c a,closure_rank c a n,ones_mem_extension _⟩

theorem mem_iff (c : Family C) (a : uncovered C i) (w : W) :
    w ∈ C ↔ clear i w ∈ lift C i ∧ (w i = 0 ↔ clear i w ∈ closure C) := by
  rw [lift,extension_at (zero_clear C i) (clear_self i w),
    in_closure c a (clear_self i w)]
  have equal : ∀ v u : W, clear i v = clear i u → v i = u i → v = u := by
    intro v u h e
    funext t
    by_cases ht : t = i
    · exact ht.symm ▸ e
    rw [← clear_other ht v,← clear_other ht u,h]
  have test (v : W) (hv : v ∈ C) : v i = 0 ↔ clear i v ∈ C := by
    refine ⟨fun z => by rw [clear_at z]; exact hv,fun h => ?_⟩
    have q := clear_inj C c.1 i v hv (clear i v) h (clear_at (clear_self i v)).symm
    exact (congrFun q i).trans (clear_self i v)
  refine ⟨fun h => ⟨⟨w,h,rfl⟩,test w h⟩,?_⟩
  rintro ⟨⟨v,hv,ev⟩,k⟩
  have t := test v hv
  rw [ev] at t
  have h : v i = w i := (by decide : ∀ u z : B, (u = 0 ↔ z = 0) → u = z) _ _ (t.trans k.symm)
  exact equal v w ev h ▸ hv

theorem recover (c : Family C) (a : uncovered C i) (e : Family E) (b : uncovered E j)
    (g : Carries (lift C i) (lift E j) p) (f : Carries (closure C) (closure E) p)
    (pj : p j = i) : Carries C E p := by
  intro w
  change w ∈ C ↔ pull p w ∈ E
  rw [mem_iff c a,mem_iff e b,clear_pull pj,g (clear i w),f (clear i w)]
  rw [show pull p w j = w i from congrArg w pj]
  rfl

end
end ThreeWeight.General.Rebuild32
