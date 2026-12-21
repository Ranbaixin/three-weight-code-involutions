module
public import HighBias

/-! Conditional on a split reference slice, five types suffice for all twists at
the three target sums. Rank is recorded by the cardinality of the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Eight Finset
open scoped Classical
set_option maxHeartbeats 1800000

noncomputable def total (q : Tri × Tri → ℤ) := ∑ x, ∑ y, twist q x y

theorem sum_at {q : Tri × Tri → ℤ} {a b : Tri} {l m : Dual} {c : B} {A : Mat}
    (e : ∀ x y, twist q (x+a) (y+b) =
        pole x * pole y * bitSign (A x y + (l x + m y + c))) :
    total q = raw A l m * bitSign c := by
  unfold total raw
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun x => ∑ y, twist q x y),sum_mul]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [Equiv.coe_addRight]
  rw [← Equiv.sum_comp (Equiv.addRight b) (twist q (x+a)),sum_mul]
  refine sum_congr rfl (fun y _ => ?_)
  simp only [Equiv.coe_addRight,e,← add_assoc,sign_mul,mul_assoc]

theorem five_types {q : Tri × Tri → ℤ} (quad : IsQuad q) (pm : IsSign q)
    (t : total q = -36 ∨ total q = -28 ∨ total q = -20) :
    ∃ (a b : Tri) (l m : Dual) (c : B) (A : Mat) (v : Tri),
      (∀ x y, twist q (x+a) (y+b) = pole x * pole y * bitSign (A x y + (l x + m y + c))) ∧
      A v=m ∧ LinearMap.ker A ≤ LinearMap.ker l ∧
      table A l m v (raw A l m) ∧ total q = raw A l m * bitSign c := by
  obtain ⟨a,b,l,m,c,A,e⟩ := normal_form quad pm
  have hs := sum_at e
  have h : high (raw A l m) := by
    unfold high
    rcases (by decide : ∀ z : B, bitSign z=1 ∨ bitSign z= -1) c with w|w <;>
      rw [w] at hs <;> omega
  obtain ⟨v,hv,ker,ty⟩ := high_table A l m h
  exact ⟨a,b,l,m,c,A,v,e,hv,ker,ty,hs⟩

end ThreeWeight.Unrestricted.Four
