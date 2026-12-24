module
public import Peer32MetricDistinct
public import Peer32Across

/-! Disjoint counts in intervals of keys and the excluded rotation at every witnessed vertex. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open scoped Classical

namespace Witness

theorem move_R (r : Witness) (a : X) (i : Y) : R ∉ isometries (r.reach a i) := by
  intro m
  have ra : h 1 0 = R := by
    change R ^ (1 : ℕ) * frobenius ^ (0 : ℕ) = R
    rw [pow_one,pow_zero,mul_one]
  have e : acted (r.reach a i) R = r.reach a i := fixed m
  rw [reach,pos,← acted_mul,mul_assoc,← ra,h_mul,mul_one,add_zero] at e
  have eq : a + doublePower i = a :=
    (separate (r:=r) (a:=a + doublePower i) (i:=i) (b:=a) (j:=i) e (.inr rfl)).1
  exact (by decide +kernel : ∀ k : Y, doublePower k ≠ 0) i (add_left_cancel (eq.trans (add_zero a).symm))

theorem label (r : Witness) (a : X) (i : Y) : Peer32.orbit D5 (r.reach a i) :=
  ⟨_,r.aff a i,act _ _⟩

end Witness

def Segment (lo hi mass : ℕ) : Prop :=
  ∃ s : Finset (Space 32), s.card = mass ∧ ∀ E ∈ s,
    ∃ r : Witness, lo ≤ r.key ∧ r.key < hi ∧ ∃ a i, r.reach a i = E

theorem glue {a b c m n} (x : Segment a b m) (y : Segment b c n)
    (ab : a ≤ b) (bc : b ≤ c) : Segment a c (m+n) := by
  obtain ⟨S,sm,h⟩ := x
  obtain ⟨T,tn,k⟩ := y
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro e se te
    obtain ⟨r,_,rb,_,_,rfl⟩ := h e se
    obtain ⟨t,bt,_,_,_,eq⟩ := k _ te
    exact (not_lt_of_ge (bt.trans (Witness.mono eq.symm))) rb
  refine ⟨S ∪ T,by rw [Finset.card_union_of_disjoint dis,sm,tn],?_⟩
  intro e hs
  rcases Finset.mem_union.mp hs with hs|hs
  · obtain ⟨r,ar,rb,eq⟩ := h _ hs
    exact ⟨r,ar,rb.trans_le bc,eq⟩
  · obtain ⟨r,br,rc,eq⟩ := k _ hs
    exact ⟨r,ab.trans br,rc,eq⟩

def size (f : Bool) : ℕ := if f then 155 else 31

theorem single (r : Witness) (lo : ℕ) (bound : lo ≤ r.key) :
    Segment lo (r.key+1) (size r.f) := by
  by_cases f : r.f = true
  · let z (k : X × Y) := r.reach k.1 k.2
    have inj : Function.Injective z := by
      rintro ⟨a,i⟩ ⟨b,j⟩ e
      have eq := Witness.separate (r:=r) (a:=a) (i:=i) (b:=b) (j:=j) e (.inl f)
      exact Prod.ext eq.1 eq.2
    refine ⟨Finset.univ.image z,?_,?_⟩
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_fin,f]
      rfl
    · intro E h
      obtain ⟨⟨a,i⟩,_,e⟩ := Finset.mem_image.mp h
      exact ⟨r,bound,Nat.lt_succ_self _,a,i,e⟩
  · let z (k : X) := r.reach k 0
    have inj : Function.Injective z := by
      intro a b e
      exact (Witness.separate (r:=r) (a:=a) (i:=0) (b:=b) (j:=0) e (.inr rfl)).1
    refine ⟨Finset.univ.image z,?_,?_⟩
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,size,ite_eq_right f]
    · intro E h
      obtain ⟨a,_,e⟩ := Finset.mem_image.mp h
      exact ⟨r,bound,Nat.lt_succ_self _,a,0,e⟩

end
end ThreeWeight.General.Peer32.Metric
