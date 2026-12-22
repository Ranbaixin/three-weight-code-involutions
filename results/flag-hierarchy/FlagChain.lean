module
public import FlagCap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Flag48
open ThreeWeight ThreeWeight.Sharp Finset Module
open scoped Classical
noncomputable section

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

lemma row_mem (i : Fin 8) : rows i ∈ C := by
  let f : Message := fun k => if k=i then 1 else 0
  refine ⟨f, ?_⟩
  change encode f = rows i
  have e (R : Fin 8 → Word) :
      f 0 • R 0 + f 1 • R 1 + f 2 • R 2 + f 3 • R 3 +
      f 4 • R 4 + f 5 • R 5 + f 6 • R 6 + f 7 • R 7 = R i := by
    fin_cases i <;> simp [f]
  exact e rows

def parent (b : Bool) : Code := if b then D else C
def stop (b : Bool) := if b then 9 else 8
def letter (b : Bool) : ℕ → Word
| 0 => rows 3 + rows 4
| 1 => rows 3 + rows 5
| 2 => rows 7
| 3 => rows 6
| 4 => rows 3
| 5 => rows 2
| 6 => if b then rows 0 + 1 else rows 0
| 7 => rows 1
| 8 => if b then rows 0 else 0
| _ => 0

def chain (b : Bool) : ℕ → Code
| 0 => ⊥
| n+1 => chain b n ⊔ Submodule.span K {letter b n}

lemma rows_in (b : Bool) (i : ℕ) : letter b i ∈ parent b := by
  have r (j : Fin 8) : rows j ∈ parent b := by
    cases b
    · exact row_mem _
    · exact leCD (row_mem _)
  by_cases h : i ≤ 8
  · interval_cases i <;> simp only [letter] <;> first
      | apply r
      | exact (parent b).add_mem (r _) (r _)
      | (cases b <;> first | exact row_mem 0 | exact leCD (row_mem 0) | exact D.add_mem (leCD (row_mem 0)) oneD | exact C.zero_mem)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ i by omega)
    rw [add_comm]
    exact (parent b).zero_mem

lemma subset (b : Bool) (r : ℕ) : chain b r ≤ parent b := by
  induction r with
  | zero => exact bot_le
  | succ n ih =>
    rw [chain]
    exact sup_le ih ((Submodule.span_singleton_le_iff_mem _ _).mpr (rows_in b n))

lemma grow (b : Bool) : Monotone (chain b) :=
  monotone_nat_of_le_succ (fun n => by rw [chain]; exact le_sup_left)

lemma gen_mem (b : Bool) (r : ℕ) (i : Fin r) : letter b i ∈ chain b r := by
  apply grow b i.isLt
  rw [chain]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

def zeroSet (b : Bool) (r : ℕ) :=
  (univ : Finset Position).filter (fun j => ∀ i : Fin r, letter b i j = 0)

lemma blanks (b : Bool) (r : ℕ) : blank (chain b r) = zeroSet b r := by
  ext j
  simp only [blank,zeroSet,mem_filter,mem_univ,true_and]
  constructor
  · exact fun h i => h ⟨_,gen_mem b r i⟩
  intro h
  suffices ∀ w ∈ chain b r, w j = 0 from fun x => this _ x.property
  induction r with
  | zero =>
    intro w hw
    rw [chain,Submodule.mem_bot] at hw
    subst w
    rfl
  | succ n ih =>
    intro w hw
    rw [chain] at hw
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have f := ih (fun i => h i.castSucc) u hu
    have e : letter b n j = 0 := h (Fin.last n)
    simp [f,e]

lemma sizes : ∀ b : Bool, ∀ i : Fin 10, i.val ≤ stop b →
    48 - (zeroSet b i.val).card = required b i.val := by decide +kernel

lemma attains (b : Bool) (r : ℕ) (hr : r ≤ stop b) : support (chain b r) = required b r := by
  rw [support,blanks]
  exact sizes b ⟨r,by cases b <;> simp [stop] at hr <;> omega⟩ hr

lemma increase : ∀ b : Bool, ∀ i : Fin 9, i.val < stop b →
    required b i.val < required b (i.val+1) := by decide +kernel

lemma dimension (b : Bool) (r : ℕ) (hr : r ≤ stop b) :
    finrank (ZMod 2) (chain b r) = r := by
  induction r with
  | zero => rw [chain,finrank_bot]
  | succ n ih =>
    have en := ih (by omega)
    have h : chain b n < chain b (n+1) := by
      apply lt_of_le_of_ne (grow b (by omega))
      intro eq
      have e := congrArg support eq
      rw [attains b _ (by omega),attains b _ hr] at e
      have i : n < 9 := by cases b <;> simp [stop] at hr <;> omega
      exact (increase b ⟨n,i⟩ hr).ne e
    have d := Submodule.finrank_lt_finrank_of_lt h
    have nz : letter b n ≠ 0 := by
      intro e
      rw [chain,e] at h
      simp at h
    have q := Submodule.finrank_sup_add_finrank_inf_eq (chain b n) (Submodule.span K {letter b n})
    rw [finrank_span_singleton nz,en] at q
    rw [en] at d
    refine le_antisymm ?_ d
    rw [chain]
    exact (Nat.le_add_right _ _).trans q.le

lemma common (n : ℕ) (h : n ≤ 6) : chain false n = chain true n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain, chain, ih (by omega)]
    have p : n ≤ 5 := by omega
    interval_cases n <;> rfl

end
end Flag48

