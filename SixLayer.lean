module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Reconstruction of six augmented columns from a weight function modulo four. -/

@[expose] public section
namespace ThreeWeight.Six
open Finset
open scoped Classical

abbrev F := ZMod 2
abbrev W := Fin 6 → F
def e (i : Fin 6) : W := fun j => if i = j then 1 else 0
def ones : W := fun _ => 1
def wt (x : W) : ℕ := ∑ i, (x i).val

variable {V : Type} [AddCommMonoid V] [Module F V]

def label (q : V → ℕ) (u v : V) : F :=
  if q (u+v) = (q u + q v) % 4 then 0 else 1

def columns (L : V →ₗ[F] W) : Set (V → F) :=
  {z | ∃ i, z = fun x => L x i}

/-- A candidate uses only q, the direction giving the constant bit and a pivot. -/
def decode (q : V → ℕ) (t u : V) : Set (V → F) :=
  {z | z = label q u ∨ ∃ v, q v = 1 ∧ q (u+v) = 2 ∧
    label q v ≠ label q (u+t) ∧ z = label q v}

def full (q : V → ℕ) : Prop :=
  ∃ f : W → V, Function.Injective (fun x => label q (f x))


private theorem flip (x : W) : wt (x + ones) + wt x = 6 := by
  rw [wt,wt,← sum_add_distrib]
  have h (i : Fin 6) : ((x + ones) i).val + (x i).val = 1 :=
    (by decide : ∀ a : F, (a + 1).val + a.val = 1) _
  simp only [h]
  simp

private theorem single (x : W) (h : wt x = 1) : ∃ i, x = e i := by
  have n : (univ.filter fun i => x i ≠ 0).card = 1 := by
    rw [← h,wt,card_filter]
    apply sum_congr rfl
    intro i _
    exact (by decide : ∀ a : F, (if a ≠ 0 then 1 else 0) = a.val) _
  obtain ⟨i,hi⟩ := card_eq_one.mp n
  refine ⟨i,?_⟩
  funext j
  have hmem : x j ≠ 0 ↔ j = i := by
    have p := Finset.ext_iff.mp hi j
    simpa using p
  by_cases eq : j = i
  · rw [e,ite_eq_left eq.symm]
    exact (by decide : ∀ a : F, a ≠ 0 → a = 1) _ (hmem.mpr eq)
  rw [e,ite_eq_right (Ne.symm eq)]
  exact not_ne_iff.mp (mt hmem.mp eq)

private theorem odd (x : W) (h : wt x % 4 = 1) :
    (∃ i, x = e i) ∨ ∃ i, x + ones = e i := by
  have := flip x
  by_cases b : wt x = 1
  · exact Or.inl (single _ b)
  exact Or.inr (single _ (by omega))

private theorem toggle (x : W) (i : Fin 6) :
    wt (e i + x) + 2 * (x i).val = 1 + wt x := by
  have h (j : Fin 6) :
      ((e i + x) j).val + (if i = j then 2 * (x j).val else 0) =
      (if i = j then 1 else 0) + (x j).val := by
    simp only [Pi.add_apply,e]
    split
    · exact (by decide : ∀ a : F, (1+a).val + 2*a.val = 1+a.val) _
    · simp
  have p := sum_congr (s₁ := univ) rfl (fun j _ => h j)
  simpa [wt,sum_add_distrib] using p

private theorem unitwt (i : Fin 6) : wt (e i) = 1 := by
  have h := toggle 0 i
  simpa [wt] using h

private theorem bits (x : W) (i : Fin 6) :
    (if wt (e i + x) % 4 = (wt (e i) % 4 + wt x % 4) % 4 then (0 : F) else 1) = x i := by
  have h := toggle x i
  rw [unitwt]
  rcases (by decide : ∀ a : F, a = 0 ∨ a = 1) (x i) with v|v <;>
    rw [v] at h ⊢
  · rw [ite_eq_left]; simp at h; omega
  · rw [ite_eq_right]; rw [show (1 : F).val = 1 by decide] at h; omega

private theorem casework : ∀ i j : Fin 6,
    wt (e j) % 4 = 1 ∧
    (i ≠ j → wt (e i + e j) % 4 = 2) ∧
    (wt (e i + (e j + ones)) % 4 = 2 → j = i) ∧
    ∃ k, (e j) k ≠ (e i + ones) k := by
  intro i j
  have h := toggle (e j) i
  rw [unitwt] at h
  refine ⟨by rw [unitwt], ?_, ?_, ?_⟩
  · intro ne
    rw [show e j i = 0 by simp [e,Ne.symm ne]] at h
    simp at h
    omega
  · rw [← add_assoc]
    have f := flip (e i + e j)
    intro m
    by_contra ne
    rw [show e j i = 0 by simp [e,ne]] at h
    simp at h
    omega
  · by_contra! b
    have eq : e j = e i + ones := funext b
    have f := flip (e i)
    rw [← eq,unitwt,unitwt] at f
    omega

private theorem cancel (x : W) : x + ones + ones = x := by
  funext i
  exact (by decide : ∀ b : F, b + 1 + 1 = b) (x i)

variable {q : V → ℕ} {L : V →ₗ[F] W}

private theorem same (hq : ∀ v, q v = wt (L v) % 4) {a b : V} (h : L a = L b) :
    label q a = label q b := by
  funext v
  simp only [label,hq,map_add,h]

theorem onto (hq : ∀ v, q v = wt (L v) % 4) (hr : full q) : Function.Surjective L := by
  obtain ⟨f,hf⟩ := hr
  have inj : Function.Injective (fun x => L (f x)) := fun _ _ h => hf (same hq h)
  intro x
  obtain ⟨y,hy⟩ := (Finite.surjective_of_injective inj) x
  exact ⟨f y,hy⟩

private theorem unit_label (hq : ∀ v, q v = wt (L v) % 4)
    {u : V} {i : Fin 6} (hu : L u = e i) :
    label q u = fun x => L x i := by
  funext x
  simp only [label,hq,map_add,hu]
  exact bits _ _

theorem recover_unit (hq : ∀ v, q v = wt (L v) % 4) (sur : Function.Surjective L)
    {t u : V} (ht : L t = ones) {i : Fin 6} (hu : L u = e i) :
    decode q t u = columns L := by
  ext z
  constructor
  · rintro (rfl|⟨v,hv,h2,ne,rfl⟩)
    · exact ⟨_,unit_label hq hu⟩
    rw [hq] at hv
    rcases odd _ hv with ⟨j,hj⟩|⟨j,hj⟩
    · exact ⟨_,unit_label hq hj⟩
    have vv : L v = e j + ones := by rw [← hj,cancel]
    rw [hq,map_add,hu,vv] at h2
    have ji := (casework i j).2.2.1 h2
    exact (ne (same hq (by rw [vv,ji,map_add,hu,ht]))).elim
  · rintro ⟨j,rfl⟩
    by_cases eq : i = j
    · exact Or.inl (unit_label hq (eq ▸ hu : L u = e j)).symm
    obtain ⟨v,hv⟩ := sur (e j)
    have data := casework i j
    refine Or.inr ⟨v,by rw [hq,hv]; exact data.1,by rw [hq,map_add,hu,hv]; exact data.2.1 eq,
      ?_,(unit_label hq hv).symm⟩
    intro h
    obtain ⟨k,hk⟩ := data.2.2.2
    obtain ⟨w,hw⟩ := sur (e k)
    have el (y : V) : label q y w = L y k := by
      have sym : label q y w = label q w y := by
        unfold label
        rw [add_comm y w,add_comm (q y)]
      rw [sym,unit_label hq hw]
    apply hk
    have a := congrFun h w
    rwa [el,el,map_add,ht,hu,hv] at a

/-- Any residue-one pivot gives two trials, one of which is exact. -/
theorem reconstruct_cover (q : V → ℕ) (L : V →ₗ[F] W) (t u : V)
    (hq : ∀ v, q v = wt (L v) % 4) (ht : L t = ones) (hr : full q) (hu : q u = 1) :
    decode q t u = columns L ∨ decode q t (u+t) = columns L := by
  rw [hq] at hu
  rcases odd _ hu with ⟨i,hi⟩|⟨i,hi⟩
  · exact Or.inl (recover_unit hq (onto hq hr) ht hi)
  · exact Or.inr (recover_unit hq (onto hq hr) ht (i := i) (by rw [map_add,ht,hi]))

end ThreeWeight.Six
