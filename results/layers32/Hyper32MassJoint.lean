module
public import Hyper32MassMove
public import Hyper32Mass

/-! Orders of automorphism groups of incident pairs. -/
@[expose] public section
namespace ThreeWeight.General.Hyper32
open Sharp32 Sep32 Sharp32.Orbit32 Group32
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

/-- The number of coordinate permutations preserving both spaces. -/
def jointOrder (D C : Space 32) : ℕ :=
  Nat.card {p : P // Carries D D p ∧ Carries C C p}

/-- Under the transitivity criterion the ambient equivalence class in D
is exactly one Aut(D)-orbit. Count its elements with stabilizer multiplicity. -/
theorem joint_mass {D C : Space 32} (hc : Member D C)
    (h : parentsIn D C = 1 ∨ (parentsIn D C = 2 ∧
      ∃ q : P, Carries C C q ∧ ¬ Carries D D q)) :
    orbitSize D C * jointOrder D C = order D := by
  let O := {E : Space 32 // Member D E ∧ Equivalent E C}
  let A := {p : P // Carries D D p ∧ Carries C C p}
  let K := {p : P // Carries D D p}
  choose g hd hs using fun x : O => movable hc.1 x.property.1.1 h x.property.2.symm
  let f : O × A → K := fun x => ⟨_,x.2.property.1.trans (hd x.1)⟩
  have inj : Function.Injective f := by
    rintro ⟨x,p⟩ ⟨y,q⟩ e
    have a : p.val * g x = q.val * g y := congrArg Subtype.val e
    have b := p.property.2.trans (hs x)
    rw [a] at b
    have eq : x = y := Subtype.ext (carries_unique_image b (q.property.2.trans (hs y)))
    subst y
    have pq : p = q := Subtype.ext (mul_right_cancel a)
    rw [pq]
  have sur : Function.Surjective f := by
    intro p
    let E := C.map (pull p.val).toLinearMap
    have he : Carries C E p.val := mem_map_pull p.val C
    have eq : Equivalent C E := ⟨p.val,he⟩
    let x : O := ⟨E,⟨le_image he p.property hc.1,eq.finrank.symm.trans hc.2.1,
      (he ones).mp hc.2.2⟩,eq.symm⟩
    have hx : Carries C x.val p.val := he
    refine ⟨(x,⟨_,p.property.trans (hd x).symm,hx.trans (hs x).symm⟩),Subtype.ext ?_⟩
    change p.val * (g x)⁻¹ * g x = p.val
    rw [mul_assoc,inv_mul_cancel,mul_one]
  exact (Nat.card_prod O A).symm.trans (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩))

theorem three_joint (D X Y Z : Space 32) (hd : order D = 4960)
    (hx : Member D X) (hy : Member D Y) (hz : Member D Z)
    (bad : ∃ p : P, Carries Y Y p ∧ ¬ Carries D D p)
    (h : order X = 10 ∧ order Y = 20 ∧ order Z = 160 ∧
      orbitSize D X = 496 ∧ orbitSize D Y = 496 ∧ orbitSize D Z = 31) :
    jointOrder D X = 10 ∧ jointOrder D Y = 10 ∧ jointOrder D Z = 160 := by
  obtain ⟨a,b,c⟩ := three_parents D X Y Z hd hx hy hz h
  obtain ⟨_,_,_,i,j,k⟩ := h
  have x := joint_mass hx (.inl a)
  have y := joint_mass hy (.inr ⟨b,bad⟩)
  have z := joint_mass hz (.inl c)
  rw [i,hd] at x
  rw [j,hd] at y
  rw [k,hd] at z
  omega

end
end ThreeWeight.General.Hyper32
