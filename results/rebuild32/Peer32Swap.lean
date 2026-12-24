module
public import Peer32Action

/-! The same-type edges are exactly the transpositions. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

open Equiv.Perm (sign)
variable {D E C Y : Space 32} {i j : Fin 32}

theorem unchanged (d : Optimal D) (c : Member D C) (h : i ≠ j)
    (g : Carries C C (Equiv.swap i j)) :
    Adj D (acted D (Equiv.swap i j)) ∧ D ⊓ acted D (Equiv.swap i j) = C := by
  have a := act D (Equiv.swap i j)
  have e := d.transfer (same a)
  have ne : acted D (Equiv.swap i j) ≠ D := by
    intro eq
    rw [eq] at a
    have hx := sign_fixed d a
    rw [Equiv.Perm.sign_swap h] at hx
    revert hx
    decide
  have m := intersection d e ne c (le_image g a c.1)
  exact ⟨⟨d,e,ne,by rw [m,c.2.1]⟩,m⟩

theorem pair_through (h : Adj D E) (he : Equivalent D E) :
    ∃ Y, Equivalent (D ⊓ E) Y ∧ Carries Y Y pairSwap := by
  have a := h.double
  have b := (pair_equiv h).mp he
  rcases h.1.cases with e|e
  · exact ⟨model 1,((table3 e).same _ h.member).mp ⟨a,b⟩,pair_rows rows3 (by decide +kernel)⟩
  · exact ⟨model 3,((table5 e).same _ h.member).mp ⟨a,b⟩,pair_rows rows5 (by decide +kernel)⟩

theorem adjacent_swap (h : Adj D E) (he : Equivalent D E) :
    ∃ i j : Fin 32, i ≠ j ∧ Carries D E (Equiv.swap i j) := by
  obtain ⟨Y,⟨p,hp⟩,hy⟩ := pair_through h he
  have g : Carries (D ⊓ E) Y p := hp
  have b := (g.trans hy).trans g.symm
  let i : Fin 32 := p 0
  let j : Fin 32 := p 1
  have ne : i ≠ j := p.injective.ne (by decide)
  have eq : p * pairSwap * p⁻¹ = Equiv.swap i j := by
    rw [pairSwap,← swap_conjugate,mul_inv_cancel_right]
  rw [eq] at b
  have hc := unchanged h.1 h.member ne b
  have fix := (second_unique h.1 h.member h.double).unique hc ⟨h,rfl⟩
  exact ⟨i,j,ne,by rw [← fix]; exact act _ _⟩

theorem pair_base {A : Space 32} (d : A = D3 ∨ A = D5) : Adj A (acted A pairSwap) := by
  rcases d with rfl|rfl
  · exact (unchanged opt3 (member_cut rows3 good3 together 0) (by decide : (0:Fin 32) ≠ 1)
      (pair_rows rows3 (by decide +kernel))).1
  · exact (unchanged opt5 (member_cut rows5 good5 together 0) (by decide : (0:Fin 32) ≠ 1)
      (pair_rows rows5 (by decide +kernel))).1

private theorem transport_swap (h : Adj D (acted D (Equiv.swap i j))) (p : P) :
    Adj (acted D p) (acted (acted D p) (Equiv.swap (p.symm i) (p.symm j))) := by
  have eq := swap_conjugate p (p.symm i) (p.symm j)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at eq
  rw [← acted_mul,← eq,acted_mul]
  exact h.map p

theorem any_swap (d : Optimal D) (ne : i ≠ j) : Adj D (acted D (Equiv.swap i j)) := by
  obtain ⟨A,hA,p,hp⟩ : ∃ A, (A = D3 ∨ A = D5) ∧ ∃ p, Carries A D p := by
    rcases d.cases with e|e
    · exact ⟨D3,.inl rfl,e.symm⟩
    · exact ⟨D5,.inr rfl,e.symm⟩
  obtain ⟨q,hq,hi,hj⟩ := Group32.images_pair A hA (p i) (p j) (p.injective.ne ne)
  have g : Carries A A q := hq
  have r := transport_swap (pair_base hA) (q⁻¹*p)
  have u : (q⁻¹*p).symm 0 = i := by
    apply (q⁻¹*p).injective
    rw [Equiv.apply_symm_apply,Equiv.Perm.mul_apply,← hi]
    exact (q.symm_apply_apply _).symm
  have v : (q⁻¹*p).symm 1 = j := by
    apply (q⁻¹*p).injective
    rw [Equiv.apply_symm_apply,Equiv.Perm.mul_apply,← hj]
    exact (q.symm_apply_apply _).symm
  rw [u,v,fixed (g.symm.trans hp)] at r
  exact r

theorem swap_criterion (d : Optimal D) :
    (Adj D E ∧ Equivalent D E) ↔
      ∃ i j : Fin 32, i ≠ j ∧ Carries D E (Equiv.swap i j) := by
  refine ⟨fun h => adjacent_swap h.1 h.2,?_⟩
  rintro ⟨i,j,ne,h⟩
  exact ⟨by rw [← fixed h]; exact any_swap d ne,same h⟩

end
end ThreeWeight.General.Peer32
