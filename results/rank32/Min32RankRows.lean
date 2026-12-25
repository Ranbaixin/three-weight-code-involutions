module
public import Min32RankTest

/-! Two families of generator rows with the constant shift built in. -/
@[expose] public section
namespace ThreeWeight.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

set_option exponentiation.threshold 1024

namespace Test

/-- The two full-support representatives, in the order 3, 5. -/
abbrev model (e : Bool) := shifted (Mark32.rows e) highOne

def L : ℕ := 0x966969963cc3c33c5aa5a55af00f0ff066999966cc3333ccaa5555aa00ffff0069699696c3c33c3ca5a55a5a0f0ff0f0999966663333cccc5555aaaaffff000069966996c33cc33ca55aa55a0ff00ff09966996633cc33cc55aa55aaff00ff00969696963c3c3c3c5a5a5a5af0f0f0f066666666ccccccccaaaaaaaa00000000

def Q (e : Bool) : ℕ := if e then
    0xccf56959f5c605c47217b1dd4b24dd4a9c0cf593a53f990e22ee2d171bdd418f90635356a9503fcb2e818bd217b2e745c09acf9cf9a9a3017e781718474b7b888bbe12d1b28d7e4c355cca550c6fa6c2db478e1be274e28665a5569f5c963a07d72828deee1b444369caf05a50f99ccd87d1b414bee2d88939336c900000000
  else
    0xc09afc59c3a555cced1dd121ee2278b472d714b171e8bd245f5039c95c6f905c5603cf65553c66f07b84e21d78bb4b88e44e278de7718e18c9c90af5caf6a3600a6c5f390953f6ac27eb724124d4dbd4b821b7d1bb1e1e4495a69aa99699333c9cf56c059fcac590b172417db24de8e82eb884ed2d872d78033fa99500000000

def word (e : Bool) (k : ℕ) := load L (idx k) ^^^ load (Q e) (idx (k >>> 5))

private theorem bare (e : Bool) (z : ℕ) (i : Fin 10) (clear : highOne i = 0)
    (hv : (Mark32.rows e) i.succ = digits z) : digits z ∈ model e := by
  have h := row_mem (Mark32.rows e) highOne i
  rw [row, clear, zero_smul, add_zero, hv] at h
  exact h

private theorem flip (e : Bool) (z : ℕ)
    (hv : (Mark32.rows e) 6 + ones = digits z) : digits z ∈ model e := by
  have h := row_mem (Mark32.rows e) highOne 5
  rw [row, show highOne 5 = 1 by rfl, one_smul] at h
  rw [← hv]
  exact h

private theorem L_mem (e : Bool) (i : Fin 32) :
    digits (load L i) ∈ model e := by
  have gen : ∀ j : Fin 32, load L j = five j
      (load L 1) (load L 2) (load L 4) (load L 8) (load L 16) := by
    decide +kernel
  apply in_table gen
  · apply bare e _ 0 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 1 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 2 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 3 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 4 rfl
    cases e <;> exact funext (by decide +kernel)

private theorem Q_mem (e : Bool) (i : Fin 32) :
    digits (load (Q e) i) ∈ model e := by
  have gen : ∀ j : Fin 32, load (Q e) j = five j
      (load (Q e) 1) (load (Q e) 2) (load (Q e) 4) (load (Q e) 8) (load (Q e) 16) := by
    cases e <;> decide +kernel
  apply in_table gen
  · apply flip e
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 6 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 7 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 8 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 9 rfl
    cases e <;> exact funext (by decide +kernel)

theorem word_mem (e : Bool) (k : ℕ) : digits (word e k) ∈ model e := by
  rw [word, xor_add]
  exact (model e).add_mem (L_mem e _) (Q_mem e _)

/-- The first five coefficients select a table row. The final two
select cosets of this table. For dimension six the fifth coefficient
is zero and only the first sixteen table rows are used. -/
def code (r s t u v x y : ℕ) (z : Slot) :=
  ((if z.1 then y else 0) ^^^ (if z.2.1 then x else 0)) ^^^ five z.2.2 r s t u v

end Test

end
end ThreeWeight.General.Min32
