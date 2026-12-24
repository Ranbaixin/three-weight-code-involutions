module
public import Sieve32Pack

/-! A terminating search over subsets. A covered prefix covers every completion. -/
@[expose] public section
namespace ThreeWeight.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def rowAt (a i : ℕ) := a >>> (744*i) % (2^744)

def visit (a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,k,x => k != 0 || hit x
  | n+1,k,x => hit x || (visit a n k x && (k == 0 || visit a n (k-1) (x + rowAt a (n+2))))

theorem trace_hit (a : ℕ) (s : Finset I) (x n : ℕ)
    (bounds : ∀ i ∈ s, 2 ≤ i.val ∧ i.val ≤ n+1) (h : visit a n s.card x) :
    ∃ t ⊆ s, hit (x + ∑ i ∈ t, rowAt a i.val) := by
  induction n generalizing s x with
  | zero =>
    have z : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by
      have := bounds i hi
      omega)
    subst s
    refine ⟨∅,by simp,?_⟩
    simpa [visit] using h
  | succ n step =>
    rw [visit,Bool.or_eq_true] at h
    rcases h with hx|h
    · exact ⟨∅,empty_subset _,by simpa using hx⟩
    rw [Bool.and_eq_true,Bool.or_eq_true] at h
    by_cases t : ∃ i ∈ s, i.val = n+2
    · obtain ⟨i,hi,eq⟩ := t
      have v : visit a n (s.erase i).card (x + rowAt a i.val) := by
        rw [card_erase_of_mem hi,eq]
        have pos := card_pos.mpr ⟨i,hi⟩
        exact h.2.resolve_left (by simp [pos.ne'])
      have b : ∀ j ∈ s.erase i, 2 ≤ j.val ∧ j.val ≤ n+1 := by
        intro j hj
        obtain ⟨ne,hj⟩ := mem_erase.mp hj
        have hn : j.val ≠ n+2 := fun h => ne (Fin.ext (h.trans eq.symm))
        have := bounds j hj
        omega
      obtain ⟨u,hu,m⟩ := step _ _ b v
      have no : i ∉ u := fun g => (mem_erase.mp (hu g)).1 rfl
      refine ⟨insert i u,insert_subset hi (hu.trans (erase_subset _ _)),?_⟩
      rwa [sum_insert no,← add_assoc]
    · apply step s x _ h.1
      intro i hi
      have no : i.val ≠ n+2 := fun e => t ⟨i,hi,e⟩
      have := bounds i hi
      omega

def seed (a b : ℕ) := b * one + rowAt a 1

def pass (a : ℕ) : Prop :=
  visit a 30 2 (seed a 5) ∧ visit a 30 4 (seed a 4) ∧ visit a 30 6 (seed a 3)

theorem extend {a b n k : ℕ}
    (u : visit a n k (seed a b)) (v : visit a n (k-1) (seed a b + rowAt a (n+2))) :
    visit a (n+1) k (seed a b) := by
  simp [visit,u,v]

end
end ThreeWeight.General.Sieve32
