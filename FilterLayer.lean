module
public import QuadProject
public import PointCode
import Mathlib.Tactic.FinCases

/-! Every ordered layer of a candidate survives the concrete list tests.
The tests do not have to accept only real layers. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Check
open Finset Anchor Grid
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def Presents (S : Finset Point) (L : List ℕ) :=
  L.Nodup ∧ S.image value = L.toFinset

theorem Presents.encode {S : Finset Point} {L : List ℕ} (h : Presents S L) : Encodes S L := by
  intro z
  rw [fourier,sum_image_list h.1 h.2]
  apply sum_congr rfl
  intro v _
  exact chi_eq v z

theorem by_perm {S : Finset Point} {vs : List Point} (h : vs.Perm S.toList) :
    Presents S (vs.map value) := by
  refine ⟨(h.nodup_iff.mpr S.nodup_toList).map injective_value,?_⟩
  ext x
  simp [h.mem_iff]

theorem separated {s : ℤ} {P : Prefix} (c : Candidate s P) {b : Tag} (hb : small b)
    {L : List ℕ} (h : Presents (P b) L) (x y : ℕ) (hx : x ∈ L) (hy : y ∈ L) :
    far x y = true := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (h.2.symm ▸ List.mem_toFinset.mpr hx : x ∈ (P b).image value)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (h.2.symm ▸ List.mem_toFinset.mpr hy : y ∈ (P b).image value)
  rw [far,← value_add]
  have check : ∀ n : Anchor.Word, (4295033110 : ℕ).testBit n.val →
      ∃ j : Fin 6, n.val = value (LinearMap.proj j) := by decide +kernel
  by_contra bad
  have f : (4295033110 : ℕ).testBit (value (u+v)) = true := by simpa using bad
  obtain ⟨j,hj⟩ := check ⟨_,value_lt (u+v)⟩ f
  exact c.units b hb _ hu _ hv j (injective_value hj)

def eligible (xs : List ℕ) :=
  decide ((xs.map (light 1)).sum = 0) && decide ((xs.map (light 2)).sum = 0) &&
  decide xs.Nodup && xs.all fun x => xs.all (far x)

theorem keep {s : ℤ} {P : Prefix} (c : Candidate s P) {b : Tag} (hb : small b)
    {L : List ℕ} (h : Presents (P b) L) : eligible L = true := by
  have bal (a : J) (ha : a = 1 ∨ a = 2) : (L.map (light a)).sum = 0 := by
    rw [sum_image_list h.1 h.2]
    simp_rw [← light_value _ ha]
    exact balance c b hb _ ha
  simp only [eligible,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨⟨bal 1 (.inl rfl),bal 2 (.inr rfl)⟩,h.1⟩,fun x hx y hy => separated c hb h x y hx hy⟩

def pool (i : Block) (L : List ℕ) := (anchored4 i L).filter eligible

theorem small_lab (i : Block) : small (label i) := by
  fin_cases i
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

end ThreeWeight.Unrestricted.Joint.Check
