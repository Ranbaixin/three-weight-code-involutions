module
public import Sieve32Check3
public import Sieve32Weight

/-! Every column of the sieve is the zero set of a word of weight 20. -/
@[expose] public section
namespace ThreeWeight.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace E3
open Odd32 (digits load idx pop pop_eq xor_add)
open Odd32.Tables (in_table five)
set_option maxHeartbeats 6200000
set_option exponentiation.threshold 768

private def L : ℕ := 0x966969963cc3c33c5aa5a55af00f0ff066999966cc3333ccaa5555aa00ffff0069699696c3c33c3ca5a55a5a0f0ff0f0999966663333cccc5555aaaaffff000069966996c33cc33ca55aa55a0ff00ff09966996633cc33cc55aa55aaff00ff00969696963c3c3c3c5a5a5a5af0f0f0f066666666ccccccccaaaaaaaa00000000

private theorem L_mem (i : I) : digits (load L i) ∈ Mark32.base false := by
  apply in_table (by decide +kernel : ∀ j : I, load L j = five j
    (load L 1) (load L 2) (load L 4) (load L 8) (load L 16))
  · exact Submodule.subset_span ⟨0,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨1,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨2,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨3,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨4,funext (by decide +kernel)⟩

private def Q : ℕ := 0x3f6503a6c3a555cc12e22edeee2278b48d28eb4e71e8bd24a0afc6365c6f905ca9fc309a553c66f0847b1de278bb4b881bb1d872e7718e183636f50acaf6a360f593a0c60953f6acd8148dbe24d4dbd447de482ebb1e1e446a5965569699333c630a93fa9fcac5904e8dbe82b24de8e8d1477b122d872d78fcc0566a00000000

private theorem Q_mem (i : I) : digits (load Q i) ∈ Mark32.base false := by
  apply in_table (by decide +kernel : ∀ j : I, load Q j = five j
    (load Q 1) (load Q 2) (load Q 4) (load Q 8) (load Q 16))
  · exact Submodule.subset_span ⟨5,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨6,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨7,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨8,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨9,funext (by decide +kernel)⟩

private def coef (j : Lane) : ℕ := 0xfe3f6fb7e5f93e2f7bd1f37c6f17c1eefb9ed3b0ebba8e7798e4f91e378adf379ddb70d9f64d6b59d5754d1f45ceb31cb32aca325c6713c3f0cc2301bfafcbeef2ba2e3b7adbb66d6b2ec1afabdabeaeaaaa8a5a94a368ba1e839f27a9b66a98e629525393e4b92a498f2378da338b22287e1785612826067e5f87b9ec799e577ddd771db755d06e1b56d1b06a9a36759664d90625815f57c5e9775a16457d5e57551525444d5314ad2949d2145d1243d0b40d023fcf83ccf0398e236cda354d1318c32f8b22b8ad2aca42689723c8c224871ec721b0661886117c5713847114440fc380d0320bc2e >>> (j.val*10)

private def word (j : Lane) := load L (idx (coef j)) ^^^ load Q (idx (coef j >>> 5))

private theorem columns : ∀ i : I, ∀ j : Lane,
    pack (rowAt table i.val) 1 (if (word j).testBit i.val then 0 else 1) j := by
  decide +kernel

theorem table_valid : Accurate (Mark32.base false) table := by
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

end E3

end
end ThreeWeight.General.Sieve32
