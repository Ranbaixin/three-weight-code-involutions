module
public import Universal

/-! Column forms, translation periods, and words below half the length. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
noncomputable section

variable {n : ℕ}

abbrev Form (C : Space n) := C →ₗ[ZMod 2] ZMod 2

def coord (C : Space n) (i : Fin n) : Form C where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Period (C : Space n) (f : Form C) : Prop :=
  ∀ i, ∃ j, coord C i + f = coord C j

def low (C : Space n) : Set C := {x : C | 2 * wt x.val < n}

end
end ThreeWeight.General.LowDual
