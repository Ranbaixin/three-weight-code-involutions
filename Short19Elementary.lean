module
public import Short13
public import Shorten19
public import ParentBound32

/-! The length-19 obstruction by shortening on six dependent coordinates. -/
public section
namespace ThreeWeight.General.Shorten

theorem even_impossible (C : Space 19) (he : ∀ x : C, 2 ∣ wt x.val)
    (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val) (hk : Module.finrank (ZMod 2) C = 10) : False := by
  obtain ⟨R,even,h,k⟩ := shorter C he hd hk
  obtain ⟨E,hE,r⟩ := Parent32.restrict (k := 5) R k
  refine no_even_13 E (fun x => even ⟨x.val,hE x.property⟩) ?_ r
  intro x hx
  exact h ⟨x.val,hE x.property⟩ (fun e => hx (Subtype.ext (congrArg (fun y : R => y.val) e)))

end ThreeWeight.General.Shorten
