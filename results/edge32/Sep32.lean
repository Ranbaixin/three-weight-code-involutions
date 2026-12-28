module
public import Sep32Normalize

/-! Separation by a single dual word of weight six. -/

@[expose] public section
namespace ThreeWeight.General.Sep32
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

private def test (w : W) : ZMod 2 :=
  w ((R ^ 0) 1) + w ((R ^ 2) 1) + w ((R ^ 3) 1) + w ((R ^ 4) 1) + w ((R ^ 9) 1) + w ((R ^ 11) 1)

private theorem dual {w : W} (hw : w ∈ D5) : test w = 0 := by
  have checked : ∀ j, test (rows5 j) = 0 := by
    simp only [test, walk]
    decide +kernel
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨j,rfl⟩ := h
    exact checked _
  | zero => simp [test]
  | add x y _ _ hx hy =>
    have ha : test (x+y) = test x + test y := by
      simp only [test,Pi.add_apply]
      ac_rfl
    rw [ha, hx, hy, add_zero]
  | smul a x _ hx =>
    have hs : test (a • x) = a * test x := by
      simp only [test, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [hs, hx, mul_zero]

private def witness : Fin 31 → Fin 11 := ![0,10,6,5,6,6,1,1,7,6,8,5,1,1,1,1,8,3,6,1,7,3,1,1,2,1,2,1,2,2,3]

private theorem fail (a : Fin 31) (ha : a ≠ 0) :
    let w := rows3 (witness a)
    w ((R ^ (a.val * 0)) 1) +
    w ((R ^ (a.val * 2)) 1) +
    w ((R ^ (a.val * 3)) 1) +
    w ((R ^ (a.val * 4)) 1) +
    w ((R ^ (a.val * 9)) 1) +
    w ((R ^ (a.val * 11)) 1) ≠ 0 := by
  simp only [walk]
  revert ha a
  decide +kernel

/-- There is no coordinate permutation between the two length-32 mother codes. -/
theorem inequivalent :
    ¬ ∃ p : Equiv.Perm (Fin 32), ∀ w : Fin 32 → ZMod 2,
      w ∈ D3 ↔ (fun i => w (p i)) ∈ D5 := by
  rintro ⟨p,hp⟩
  obtain ⟨q,a,hq,ha,hwalk⟩ := normalize (p := p) hp
  have hm : rows3 (witness a) ∈ D3 := Submodule.subset_span ⟨witness a,rfl⟩
  have hz := dual ((hq _).mp hm)
  simp only [test,hwalk] at hz
  exact fail a ha hz

end ThreeWeight.General.Sep32
