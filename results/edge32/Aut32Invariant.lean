module
public import Aut32Graph

/-! A local isomorphism invariant. For vertices i and j sum over neighbors of j
the squared common-neighbor count with i. Fixing one distinguished vertex then
forces many further vertices to be fixed. -/
@[expose] public section
namespace ThreeWeight.General.Group32
open Sep32 Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def total : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun r => f r.succ)

theorem total_eq (n : ℕ) (f : Fin n → ℕ) :
    total n f = ∑ i, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Fin.sum_univ_succ]

def common (G : Graph) (i j : I) : ℕ :=
  total 32 (fun k => if link G i k && link G j k then 1 else 0)

def score (G : Graph) (i j : I) : ℕ :=
  total 32 (fun k => if link G j k then common G i k ^ 2 else 0)

theorem score_eq (D : Space 32) {p : P} (h : p ∈ isometries D)
    (f : PairFix p) {G : Graph} (e : Models D G) (i j : I) :
    score G (p i) (p j) = score G i j := by
  have link_p (x y) : link G (p x) (p y) = link G x y := by
    apply Bool.eq_iff_iff.mpr
    rw [e,e,edge_iff h f]
  have v (x y) : common G (p x) (p y) = common G x y := by
    unfold common
    rw [total_eq,total_eq]
    symm
    apply Fintype.sum_equiv p
    intro k
    rw [link_p,link_p]
  unfold score
  rw [total_eq,total_eq]
  symm
  apply Fintype.sum_equiv p
  intro k
  rw [link_p,v]

def Diagonal (G : Graph) (d : I → ℕ) : Prop :=
  (∀ i, score G i i = d i) ∧
  total 32 (fun i => if d i = d 2 then 1 else 0) = 10
instance (G : Graph) (d : I → ℕ) : Decidable (Diagonal G d) := by
  unfold Diagonal
  infer_instance

def Slice (G : Graph) (v : I → ℕ) (m : ℕ) : Prop :=
  (∀ i, score G 2 i = v i) ∧ 21 ≤ total 32 (fun i => if m.testBit i.val then 1 else 0) ∧
  ∀ i j, m.testBit i.val = true → v j = v i → j = i
instance (G : Graph) (v : I → ℕ) (m : ℕ) : Decidable (Slice G v m) := by
  unfold Slice
  infer_instance

theorem at_most_ten (D : Space 32) {G : Graph} (e : Models D G)
    {d : I → ℕ} (diag : Diagonal G d) :
    ∃ s : Finset I, s.card = 10 ∧ ∀ p ∈ isometries D, PairFix p → p 2 ∈ s := by
  refine ⟨univ.filter fun i => d i = d 2,?_,?_⟩
  · rw [card_filter,← total_eq]
    exact diag.2
  intro p h f
  exact mem_filter.mpr ⟨mem_univ _,by rw [← diag.1,← diag.1,score_eq D h f e]⟩

private theorem rigid (D : Space 32) (dist : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (sep : ∀ i j, (∀ w ∈ D, w i = w j) → i = j)
    (p : P) (h : p ∈ isometries D) (s : Finset I) (many : 21 ≤ s.card)
    (fixes : ∀ i ∈ s, p i = i) : p = 1 := by
  apply Equiv.ext
  intro i
  change p i = i
  apply sep
  intro w hw
  let x : D := ⟨(fun k => w (p k)) + w,D.add_mem ((h w).mp hw) hw⟩
  have bound : wt x.val ≤ 32 - s.card := by
    have a : wt x.val ≤ (univ \ s).card := by
      apply card_le_card
      intro k hk
      refine mem_sdiff.mpr ⟨mem_univ _,fun hc => (mem_filter.mp hk).2 ?_⟩
      change w (p k) + w k = 0
      rw [fixes k hc]
      exact (by decide : ∀ u : ZMod 2, u + u = 0) _
    simpa [card_sdiff_of_subset (subset_univ s)] using a
  have z : x = 0 := by
    by_contra ne
    have := dist x ne
    omega
  exact (by decide : ∀ u v : ZMod 2, u+v = 0 → u=v) _ _ (congrFun (congrArg Subtype.val z) i)

theorem fix_three (D : Space 32) (dist : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (sep : ∀ i j, (∀ w ∈ D, w i = w j) → i = j)
    {G : Graph} (e : Models D G)
    {v : I → ℕ} {m : ℕ} (sl : Slice G v m)
    (p : P) (h : p ∈ isometries D) (f : PairFix p) (b : p 2 = 2) : p = 1 := by
  refine rigid D dist sep p h (univ.filter fun i => m.testBit i.val) ?_ ?_
  · rw [card_filter,← total_eq]
    exact sl.2.1
  intro i hi
  apply sl.2.2 i _ (mem_filter.mp hi).2
  have q := score_eq D h f e 2 i
  rw [b,sl.1,sl.1] at q
  exact q

theorem separated (A : Rows) (c : I → Col) (ok : packOK A c)
    (inj : ∀ i j, c i = c j → i = j) :
    ∀ i j, (∀ w ∈ Submodule.span (ZMod 2) (Set.range A), w i = w j) → i = j := by
  intro i j h
  apply inj
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have g := h _ (Submodule.subset_span (show A ⟨k,hk⟩ ∈ Set.range A from ⟨_,rfl⟩))
  rw [ok,ok] at g
  exact (by decide : ∀ x y : Bool, (if x then (1:ZMod 2) else 0) =
    (if y then 1 else 0) → x = y) _ _ g

end ThreeWeight.General.Group32
