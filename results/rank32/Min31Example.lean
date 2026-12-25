module
public import Min31WitnessData
public import Pad31Basic
public import Force31

/-! In every optimal length-31 code, a six-dimensional subcode has a
five-dimensional span of its minimum words. The two numerical certificates
are checked on the padded models. No coordinate is prescribed in the theorem. -/
@[expose] public section
namespace ThreeWeight.General.Min31
open Sharp32 Sharp32.Orbit32
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Both ten-dimensional models on 32 positions with position zero fixed to zero. -/
theorem example_base (e : Bool) : SixExample (Mark32.base e) :=
  Witness.realize (Witness.checked e) _ LinearMap.id (fun _ hw => hw) (fun _ _ => rfl)

/-- Delete the redundant zero position. -/
theorem example_deleted (e : Bool) :
    SixExample ((Mark32.base e).map (Pin32.puncture 0)) := by
  apply Witness.realize (Witness.checked e) _ (Pin32.puncture 0)
  · exact fun w hw => ⟨w,hw,rfl⟩
  · intro w hw
    have h := Pin32.wt_puncture 0 w
    have z : w 0 = 0 := Mark32.base_zero e ⟨w,hw⟩
    rw [ite_eq_left z, zero_add] at h
    exact h.symm

private theorem transfer (D : Space 31) (e : Bool)
    (he : Equivalent (Mark32.base e) (Pad31.pad D)) : SixExample D := by
  obtain ⟨p,hp⟩ := he
  let j := Fin.last 31
  have inside (w) (hw : w ∈ Mark32.base e) : pull p w ∈ Pad31.pad D := (hp w).mp hw
  apply Witness.realize (Witness.checked e) _ ((Pin32.puncture j).comp (pull p).toLinearMap)
  · intro w hw
    have eq : Pin32.puncture j (pull p w) = fun i : Fin 31 => pull p w i.castSucc := by
      funext i
      change pull p w (j.succAbove i) = _
      rw [show j = Fin.last 31 from rfl, Fin.succAbove_last_apply]
    change Pin32.puncture j (pull p w) ∈ D
    rw [eq]
    exact ((Pad31.mem_pad D _).mp (inside w hw)).1
  · intro w hw
    have h := Pin32.wt_puncture j (pull p w)
    have z : pull p w j = 0 := ((Pad31.mem_pad D _).mp (inside w hw)).2
    rw [pull_weight, ite_eq_left z, zero_add] at h
    exact h.symm

/-- At dimension six the minimum words can span just a hyperplane, in
every binary linear [31,10] code of minimum distance at least twelve. -/
theorem six_in_every (D : Space 31) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 10) :
    ∃ C : Space 31, C ≤ D ∧ Module.finrank (ZMod 2) C = 6 ∧
      Nat.card {x : C // wt x.val = 12} = 21 ∧
      Nat.card {x : C // wt x.val = 16} = 25 ∧
      Nat.card {x : C // wt x.val = 20} = 17 ∧
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {w | w ∈ C ∧ wt w = 12}) = 5 ∧
      Submodule.span (ZMod 2) {w | w ∈ C ∧ wt w = 12} < C := by
  have hw := (Pad31.allowed_pad D).mpr (Base31.forced D hd hk)
  rcases Pin32.classify_zero _ hw ((Pad31.finrank_pad D).trans hk)
      (Fin.last 31) (Pad31.zero_last D) with h|h
  · exact transfer D false h.equivalent.symm
  · exact transfer D true h.equivalent.symm

end
end ThreeWeight.General.Min31
