module
public import Edge32Spectrum

/-! The ten generator rows and two independent tables of 32 linear combinations. -/
@[expose] public section
namespace ThreeWeight.General.Edge32.Y3
open Sep32 Sharp32 Sharp32.Orbit32 Mass32 Deep32 Hyper32 Odd32 Odd32.Tables Hit32
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384

def C : Space 32 := modified rows3
def linear : ℕ := 0x966969963cc3c33c5aa5a55af00f0ff066999966cc3333ccaa5555aa00ffff0069699696c3c33c3ca5a55a5a0f0ff0f0999966663333cccc5555aaaaffff000069966996c33cc33ca55aa55a0ff00ff09966996633cc33cc55aa55aaff00ff00969696963c3c3c3c5a5a5a5af0f0f0f066666666ccccccccaaaaaaaa00000000
def quadratic : ℕ := 0x3f6503a7c3a555cc12e22edfee2278b48d28eb4f71e8bd24a0afc6375c6f905ca9fc309b553c66f0847b1de378bb4b881bb1d873e7718e183636f50bcaf6a360f593a0c70953f6acd8148dbf24d4dbd447de482fbb1e1e446a5965579699333c630a93fb9fcac5904e8dbe83b24de8e8d1477b132d872d78fcc0566b00000000

private theorem linear_mem (i : I) : digits (load linear i) ∈ shifted (change rows3) 0 := by
  apply in_table (by decide +kernel : ∀ j : I, load linear j = five j
    (load linear 1) (load linear 2) (load linear 4) (load linear 8) (load linear 16))
  · exact Submodule.subset_span ⟨0, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨1, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨2, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨3, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨4, funext (by decide +kernel)⟩

private theorem quadratic_mem (i : I) : digits (load quadratic i) ∈ shifted (change rows3) 0 := by
  apply in_table (by decide +kernel : ∀ j : I, load quadratic j = five j
    (load quadratic 1) (load quadratic 2) (load quadratic 4) (load quadratic 8) (load quadratic 16))
  · exact Submodule.subset_span ⟨5, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨6, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨7, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨8, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨9, funext (by decide +kernel)⟩

theorem words (x : W) :
    x ∈ C ↔ ∃ a b : I, x = digits (bits linear quadratic a b) :=
  span_words (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) linear_mem quadratic_mem x

theorem full : Projective C := projective rows3 (by decide +kernel)

theorem parity_zero : parityAt C 0 := parity words (by decide +kernel)

private theorem values : histogramTest linear quadratic := by decide +kernel

theorem profile : far C ∧ Module.finrank B C = 10 ∧ Spectrum C :=
  distribution (by decide +kernel) (by decide +kernel) (by decide +kernel)
    words (by decide +kernel) values

end
end ThreeWeight.General.Edge32.Y3
