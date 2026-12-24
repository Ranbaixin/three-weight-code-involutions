module
public import Sieve32Check5
public import Sieve32Weight

/-! Every column of the sieve is the zero set of a word of weight 20. -/
@[expose] public section
namespace ThreeWeight.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace E5
open Odd32 (digits load idx pop pop_eq xor_add)
open Odd32.Tables (in_table five)
set_option maxHeartbeats 6200000
set_option exponentiation.threshold 768

private def L : ℕ := 0x966969963cc3c33c5aa5a55af00f0ff066999966cc3333ccaa5555aa00ffff0069699696c3c33c3ca5a55a5a0f0ff0f0999966663333cccc5555aaaaffff000069966996c33cc33ca55aa55a0ff00ff09966996633cc33cc55aa55aaff00ff00969696963c3c3c3c5a5a5a5af0f0f0f066666666ccccccccaaaaaaaa00000000

private theorem L_mem (i : I) : digits (load L i) ∈ Mark32.base true := by
  apply in_table (by decide +kernel : ∀ j : I, load L j = five j
    (load L 1) (load L 2) (load L 4) (load L 8) (load L 16))
  · exact Submodule.subset_span ⟨0,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨1,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨2,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨3,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨4,funext (by decide +kernel)⟩

private def Q : ℕ := 0xf330a96a9f5c605cb8de84e2d4b24dd4563f30a63a53f9901dd11d2e71bdd41806f9caca6a9503fc4d17e742217b2e74a3f65306cf9a9a30e8187e8e8474b7b877441ed21b28d7e43caa335a50c6fa6cd24b871ebe274e2899a5aa96f5c963a0828d7d72eee1b444c96350faa50f99cc2782e4be4bee2d886c6cc93600000000

private theorem Q_mem (i : I) : digits (load Q i) ∈ Mark32.base true := by
  apply in_table (by decide +kernel : ∀ j : I, load Q j = five j
    (load Q 1) (load Q 2) (load Q 4) (load Q 8) (load Q 16))
  · exact Submodule.subset_span ⟨5,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨6,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨7,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨8,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨9,funext (by decide +kernel)⟩

private def coef (j : Lane) : ℕ := 0xffbf8fdff4f9fe2f73dbf63d7f27c1effbaedbb5ebba8e6797e5391e2b81dfb75db76cda362d5753d3b49d0f42cf334cbb24c8f21c7f1ac330bc0f01bf2f6bbeebba2e6b7ed8b36cbb26c8afeb6aaaa6a92a1a7699a2688a1e829f67c9d27199a6297e5d9665292a438fa3d8d2308b22b86e1384a1083e057f9fa7e1f37b9e1759d5745d073dcd6e5b66c9b16b9a267d9965d906358c5d5745bd6c5996456d5753d4d529444ed394b529495234751242d07419053f8fa3dcf23c4f0370d133cce324c52ecb82a8a829ca62749323085210831f07a1e0701ac651785b1545311c440e8360cc320a827 >>> (j.val*10)

private def word (j : Lane) := load L (idx (coef j)) ^^^ load Q (idx (coef j >>> 5))

private theorem columns : ∀ i : I, ∀ j : Lane,
    pack (rowAt table i.val) 1 (if (word j).testBit i.val then 0 else 1) j := by
  decide +kernel

theorem table_valid : Accurate (Mark32.base true) table := by
  intro j
  refine ⟨digits (word j),?_,?_,?_⟩
  · rw [word,xor_add]
    exact Submodule.add_mem _ (L_mem _) (Q_mem _)
  · rw [← pop_eq]
    exact (by decide +kernel : ∀ r : Lane, pop (word r) = 20) j
  · intro i
    have z : tally (digits (word j)) i = (if (word j).testBit i.val then 0 else 1) := by
      unfold tally digits
      split_ifs <;> simp_all
    rw [z]
    exact columns i j

end E5

end
end ThreeWeight.General.Sieve32
