module
public import Edge32Spectrum

/-! The ten generator rows and two independent tables of 32 linear combinations. -/
@[expose] public section
namespace ThreeWeight.General.Edge32.Y5
open Sep32 Sharp32 Sharp32.Orbit32 Mass32 Deep32 Hyper32 Odd32 Odd32.Tables Hit32
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384

def C : Space 32 := modified rows5
def linear : ℕ := 0x966969963cc3c33c5aa5a55af00f0ff066999966cc3333ccaa5555aa00ffff0069699696c3c33c3ca5a55a5a0f0ff0f0999966663333cccc5555aaaaffff000069966996c33cc33ca55aa55a0ff00ff09966996633cc33cc55aa55aaff00ff00969696963c3c3c3c5a5a5a5af0f0f0f066666666ccccccccaaaaaaaa00000000
def quadratic : ℕ := 0xf330a96b9f5c605cb8de84e3d4b24dd4563f30a73a53f9901dd11d2f71bdd41806f9cacb6a9503fc4d17e743217b2e74a3f65307cf9a9a30e8187e8f8474b7b877441ed31b28d7e43caa335b50c6fa6cd24b871fbe274e2899a5aa97f5c963a0828d7d73eee1b444c96350fba50f99cc2782e4bf4bee2d886c6cc93700000000

private theorem linear_mem (i : I) : digits (load linear i) ∈ shifted (change rows5) 0 := by
  apply in_table (by decide +kernel : ∀ j : I, load linear j = five j
    (load linear 1) (load linear 2) (load linear 4) (load linear 8) (load linear 16))
  · exact Submodule.subset_span ⟨0, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨1, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨2, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨3, funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨4, funext (by decide +kernel)⟩

private theorem quadratic_mem (i : I) : digits (load quadratic i) ∈ shifted (change rows5) 0 := by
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

theorem full : Projective C := projective rows5 (by decide +kernel)

theorem parity_zero : parityAt C 0 := parity words (by decide +kernel)

private theorem values : histogramTest linear quadratic := by decide +kernel

theorem profile : far C ∧ Module.finrank B C = 10 ∧ Spectrum C :=
  distribution (by decide +kernel) (by decide +kernel) (by decide +kernel)
    words (by decide +kernel) values

end
end ThreeWeight.General.Edge32.Y5
