module
public import Peer32Generators
public import Hyper32Iso

/-! The five-dimensional affine action in the given coordinate labelling. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Sep32 Group32 Sharp32 Hyper32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem val_add (x y : I) : (x ^^^ y).val = x.val ^^^ y.val :=
  Fin.xor_val_of_two_pow (w := 5) x y

private theorem shuffle (x y z : I) : ((x ^^^ y) ^^^ z) ^^^ y = x ^^^ z := by
  apply Fin.ext
  simp only [val_add]
  rw [Nat.xor_assoc,Nat.xor_comm z.val y.val,← Nat.xor_assoc,Nat.xor_assoc x.val,
    Nat.xor_self,Nat.xor_zero]

private theorem three (p : P) (h : ∀ x y : I, p (x ^^^ y) = (p x ^^^ p y) ^^^ p 0)
    (x y z : I) : p ((x ^^^ y) ^^^ z) = (p x ^^^ p y) ^^^ p z := by
  rw [h,h,shuffle]

/-- Permutations preserving the binary affine combination of any two
points and the origin. The coordinate bits have weights 1, 2, 4, 8 and 16. -/
def affine : Subgroup P where
  carrier := {p | ∀ x y : I, p (x ^^^ y) = (p x ^^^ p y) ^^^ p 0}
  one_mem' := by
    intro x y
    exact (by decide +kernel : ∀ i : I, i = i ^^^ 0) (x ^^^ y)
  mul_mem' := by
    intro p q hp hq x y
    rw [Equiv.Perm.mul_apply,hq,three p hp]
    rfl
  inv_mem' := by
    intro p hp x y
    apply p.injective
    rw [three p hp]
    simp
    exact (by decide +kernel : ∀ i : I, i = i ^^^ 0) (x ^^^ y)

theorem in_affine : isometries D3 ≤ affine := by
  apply generated
  · change ∀ x y : I, translation (x ^^^ y) = (translation x ^^^ translation y) ^^^ translation 0
    decide +kernel
  · change ∀ x y : I, frobenius (x ^^^ y) = (frobenius x ^^^ frobenius y) ^^^ frobenius 0
    decide +kernel
  · change ∀ x y : I, R (x ^^^ y) = (R x ^^^ R y) ^^^ R 0
    decide +kernel

theorem match_mem : matchPerm ∈ affine := by
  change ∀ x y : I, matchPerm (x ^^^ y) = (matchPerm x ^^^ matchPerm y) ^^^ matchPerm 0
  decide +kernel

end
end ThreeWeight.General.Peer32
