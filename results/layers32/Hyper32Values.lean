module
public import Hyper32Rep
public import Hit32
public import Hyper32Sample0
public import Hyper32Sample1
public import Hyper32Sample2
public import Hyper32Sample3
public import Hyper32Sample4
import Mathlib.Tactic.FinCases

/-! The four-point statistic distinguishes the nine candidates. -/
@[expose] public section
namespace ThreeWeight.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32

open Hit32 (transversals invariant)

def slot : Fin 9 → Fin 4 ⊕ Fin 5 :=
  ![.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4]

def nine (i : Fin 9) : Space 32 := family (slot i)

def score : Fin 9 → ℕ := ![230,930,305,1085,270,240,390,280,160]

theorem nine_score (i : Fin 9) : transversals (nine i) = score i := by
  fin_cases i
  · exact Hit32.Check0.answer
  · exact Hit32.Check1.answer
  · exact Hit32.Check2.answer
  · exact Hit32.Check3.answer
  · exact Sample0.answer
  · exact Sample1.answer
  · exact Sample2.answer
  · exact Sample3.answer
  · exact Sample4.answer

theorem score_injective : Function.Injective score :=
  fun {i j} => (show ∀ a b : Fin 9, score a = score b → a = b by decide +kernel) i j

theorem nine_unique (i j : Fin 9) (h : Equivalent (nine i) (nine j)) : i = j := by
  apply score_injective
  rw [← nine_score,← nine_score]
  exact invariant h

theorem model_distinct (i j : Fin 5) (h : Equivalent (model i) (model j)) : i = j := by
  let embed : Fin 5 → Fin 9 := ![4,5,6,7,8]
  have e (k : Fin 5) : nine (embed k) = model k := by fin_cases k <;> rfl
  have g : embed i = embed j := nine_unique _ _ (by rwa [e,e])
  exact (show ∀ a b : Fin 5, embed a = embed b → a = b by
    unfold embed; decide +kernel) i j g

end
end ThreeWeight.General.Hyper32
