module
public import Sep32Rotation
import Mathlib.Tactic.Ring

/-! The link of an unordered pair of positions. Two further distinct
vertices are adjacent when the four columns sum to a pair of columns.
The proof of invariance uses all words. The finite checks need only rows. -/
@[expose] public section
namespace ThreeWeight.General.Group32
open Sep32 Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

abbrev I := Fin 32
abbrev Col := BitVec 11
abbrev Rows := Fin 11 → W
abbrev Graph := I → ℕ

def Good (i j : I) : Prop :=
  i ≠ 0 ∧ i ≠ 1 ∧ j ≠ 0 ∧ j ≠ 1 ∧ i ≠ j
instance (i j : I) : Decidable (Good i j) := by unfold Good; infer_instance

def Edge (D : Space 32) (i j : I) : Prop :=
  Good i j ∧ ∃ a b : I, ∀ w ∈ D, w 0 + w 1 + w i + w j = w a + w b

def PairFix (p : P) : Prop :=
  (p 0 = 0 ∧ p 1 = 1) ∨ (p 0 = 1 ∧ p 1 = 0)

theorem Edge.map {p : P} {D : Space 32} (h : p ∈ isometries D)
    (f : PairFix p) {i j : I} (e : Edge D i j) : Edge D (p i) (p j) := by
  obtain ⟨⟨i0,i1,j0,j1,ne⟩,a,b,H⟩ := e
  refine ⟨?_,p a,p b,?_⟩
  · have d : p i ≠ p 0 ∧ p i ≠ p 1 ∧ p j ≠ p 0 ∧ p j ≠ p 1 ∧ p i ≠ p j :=
      ⟨p.injective.ne i0,p.injective.ne i1,p.injective.ne j0,p.injective.ne j1,p.injective.ne ne⟩
    rcases f with ⟨f,g⟩|⟨f,g⟩ <;> rw [f,g] at d
    · exact d
    · exact ⟨d.2.1,d.1,d.2.2.2.1,d.2.2.1,d.2.2.2.2⟩
  intro w hw
  have hh : w (p 0) + w (p 1) + w (p i) + w (p j) = w (p a) + w (p b) :=
    H _ ((h w).mp hw)
  rcases f with ⟨f,g⟩|⟨f,g⟩ <;> rw [f,g] at hh
  · exact hh
  · rwa [add_comm (w 0) (w 1)]

theorem edge_iff {p : P} {D : Space 32} (h : p ∈ isometries D)
    (f : PairFix p) (i j : I) : Edge D (p i) (p j) ↔ Edge D i j := by
  have fi : PairFix p⁻¹ := by
    rcases f with ⟨f,g⟩|⟨f,g⟩
    · exact Or.inl ⟨p.symm_apply_eq.mpr f.symm,p.symm_apply_eq.mpr g.symm⟩
    · exact Or.inr ⟨p.symm_apply_eq.mpr g.symm,p.symm_apply_eq.mpr f.symm⟩
  refine ⟨fun e => ?_, Edge.map h f⟩
  simpa using Edge.map ((isometries D).inv_mem h) fi e

def packOK (A : Rows) (c : I → Col) : Prop :=
  ∀ r i, A r i = if (c i).getLsbD r.val then 1 else 0
instance (A : Rows) (c : I → Col) : Decidable (packOK A c) := by
  unfold packOK
  infer_instance

private def zz (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem addbit (x y : Bool) : zz (x ^^ y) = zz x + zz y := by
  revert x y
  decide

def quad (c : I → Col) (i j : I) : Col := c 0 ^^^ c 1 ^^^ c i ^^^ c j

theorem columns (A : Rows) (c : I → Col) (ok : packOK A c)
    (i j a b : I) :
    (∀ w ∈ Submodule.span (ZMod 2) (Set.range A),
       w 0 + w 1 + w i + w j = w a + w b) ↔ quad c i j = c a ^^^ c b := by
  have row (r : Fin 11) :
      A r 0 + A r 1 + A r i + A r j = A r a + A r b ↔
      (quad c i j).getLsbD r.val = (c a ^^^ c b).getLsbD r.val := by
    have inj (x y : Bool) : zz x = zz y ↔ x = y :=
      (by decide : ∀ u v, zz u = zz v ↔ u = v) x y
    rw [← inj]
    have rep (x : I) : A r x = zz ((c x).getLsbD r.val) := ok r x
    simp only [quad,BitVec.getLsbD_xor,addbit,rep]
  constructor
  · intro h
    exact BitVec.eq_of_getLsbD_eq fun r hr =>
      (row ⟨r,hr⟩).mp (h _ (Submodule.subset_span ⟨_,rfl⟩))
  intro h w hw
  obtain ⟨v,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hw
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  simp only [← mul_add]
  rw [(row r).mpr (by rw [h])]

def link (G : Graph) (i j : I) : Bool := (G i).testBit j.val

/-- A certificate for the sufficient and the necessary direction separately.
The large integer marks possible pair sums. The two packed endpoints supplied
for a positive cell are checked directly on the generator columns. -/
def tableOK (G : Graph) (c : I → Col) (mask : ℕ) (b : I → ℕ) : Prop :=
  (∀ a t : I, mask.testBit ((c a ^^^ c t).toNat) = true) ∧
  ∀ i j, if link G i j then Good i j ∧
      quad c i j = c ⟨((b i >>> (10*j.val)) % 32),Nat.mod_lt _ (by decide)⟩ ^^^
        c ⟨((b i >>> (10*j.val+5)) % 32),Nat.mod_lt _ (by decide)⟩
    else Good i j → mask.testBit (quad c i j).toNat = false
instance (G : Graph) (c : I → Col) (mask : ℕ) (b : I → ℕ) :
    Decidable (tableOK G c mask b) := by unfold tableOK; infer_instance

def Models (D : Space 32) (G : Graph) : Prop :=
  ∀ i j : I, link G i j = true ↔ Edge D i j

theorem models (A : Rows) (G : Graph) (c : I → Col) (mask : ℕ) (b : I → ℕ)
    (hc : packOK A c) (ok : tableOK G c mask b) :
    Models (Submodule.span (ZMod 2) (Set.range A)) G := by
  intro i j
  have h := ok.2 i j
  split at h
  next hi =>
    exact ⟨fun _ => ⟨h.1,_,_,(columns A c hc i j _ _).mpr h.2⟩,fun _ => hi⟩
  next hi =>
    refine ⟨fun e => (hi e).elim,?_⟩
    rintro ⟨hg,a,b',he⟩
    have m := h hg
    rw [(columns A c hc i j _ _).mp he,ok.1] at m
    contradiction

end ThreeWeight.General.Group32
