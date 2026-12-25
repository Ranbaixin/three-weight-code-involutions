module
public import Hit32Defs
public import Odd32Test
public import Four32

/-! Exact product parameterization of every word of a shifted complement. -/
@[expose] public section
namespace ThreeWeight.General.Hit32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Odd32 (I idx load digits xor_add join addTable digits_add pop pop_eq)
open Sharp32.Orbit32

def bits (l q : ℕ) (a b : I) : ℕ := load l a ^^^ load q b

def cell (a b : I) : ℕ := 32 * a.val + b.val

def block (i : Fin 10) : I × I :=
  if i.val < 5 then (idx (1 <<< i.val),0) else (0,idx (1 <<< (i.val - 5)))

abbrev rowsMatch (r : Rows) (u : Point) (l q : ℕ) :=
  ∀ (i : Fin 10) (j : I), row r u i j = digits (bits l q (block i).1 (block i).2) j

theorem span_words {r : Rows} {u : Point} {l q : ℕ}
    (hl : addTable l) (hq : addTable q)
    (h0 : load l 0 = 0 ∧ load q 0 = 0) (h : rowsMatch r u l q)
    (el : ∀ i : I, digits (load l i) ∈ shifted r u)
    (eq : ∀ i : I, digits (load q i) ∈ shifted r u) (x : W) :
    x ∈ shifted r u ↔ ∃ a b : I, x = digits (bits l q a b) := by
  constructor
  · intro hx
    have zero : ∃ a b : I, (0 : W) = digits (bits l q a b) := by
      refine ⟨0,0,?_⟩
      rw [bits,h0.1,h0.2]
      exact funext (by decide +kernel)
    change x ∈ Submodule.span (ZMod 2) (Set.range (row r u)) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨_,_,funext (h i)⟩
    | zero => exact zero
    | add x y _ _ hx hy =>
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      refine ⟨join a c,join b d,?_⟩
      simp only [bits,xor_add,digits_add hl,digits_add hq]
      ac_rfl
    | smul a x _ hx =>
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl|rfl
      · rw [zero_smul]; exact zero
      · rw [one_smul]; exact hx
  · rintro ⟨a,b,rfl⟩
    rw [bits,xor_add]
    exact (shifted r u).add_mem (el _) (eq _)


end
end ThreeWeight.General.Hit32
