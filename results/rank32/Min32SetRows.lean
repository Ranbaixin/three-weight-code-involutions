module
public import Min32SetTest
public import Min32RankRows
public import Min31WitnessData
import all Min31WitnessData

/-! Lookup tables for the four ambient generator matrices. -/
@[expose] public section
namespace ThreeWeight.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace Seeds

/-- Exponent 3 or 5, with zero column z=true or full support z=false. -/
def parent (z e : Bool) : Space 32 :=
  if z then Mark32.base e else Test.model e

def word (z e : Bool) (k : ℕ) :=
  if z then (load Test.L (idx k) ^^^ load (Min31.Witness.Q e) (idx (k >>> 5)))
  else Test.word e k

theorem word_mem (z e : Bool) (k : ℕ) :
    digits (word z e k) ∈ parent z e := by
  cases z
  · exact Test.word_mem e k
  · simp only [parent,word,↓reduceIte,xor_add]
    exact (Mark32.base e).add_mem (Min31.Witness.L_mem e _) (Min31.Witness.Q_mem e _)

theorem rows (z e : Bool) (a b c d f t : ℕ)
    (h : ∀ i : Fin 32, load t i = word z e (five i a b c d f)) (i : Fin 32) :
    digits (load t i) ∈ parent z e := by
  rw [h]
  exact word_mem z e _

end Seeds


end
end ThreeWeight.General.Min32
