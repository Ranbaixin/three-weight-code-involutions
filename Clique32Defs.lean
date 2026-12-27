module
public import Mathlib.Data.List.Basic

/-! Tables used in the necessary-condition search on 20 binary positions.
Position 0 is the least significant bit. The high position, 19, is zero
for the normalized rows. -/

@[expose] public section
namespace ThreeWeight.General.Clique32

def P : List ℕ :=
  [3,6,12,15,17,23,24,27,29,30,1,2,4,8,11,13,16,21,22,26]

def masks : List ℕ :=
  [954130,284311,665205,902729,181689,711045,305511,215387,
   805547,946402,626910,430894,516156,582604,984048]

def pop5 (x : ℕ) : ℕ := (55157063682984551670960690248 >>> (3*x)) % 8
def pop10 (x : ℕ) : ℕ := pop5 (x % 32) + pop5 (x / 32)
def pop (x : ℕ) : ℕ := pop10 (x % 1024) + pop10 (x / 1024)

def Valid (r : ℕ) : Prop :=
  r < 524288 ∧ pop r = 10 ∧
  (pop (r ^^^ 1047552) = 8 ∨ pop (r ^^^ 1047552) = 12) ∧
    ∀ s ∈ masks, pop (r ^^^ s) = 8 ∨ pop (r ^^^ s) = 12

instance (r : ℕ) : Decidable (Valid r) := by unfold Valid; infer_instance

def reps : List ℕ :=
  [15737,16057,23925,24028,24378,24492,28028,28138,28570,30067,30170,30704,31450,55676]

def solutions : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(15737, 88638,176797,368336,411893),
   (15737, 91975,167908,369577,423308),
   (16057,169191,217909,288244,368480),
   (16057,174686,224652,285517,369113),
   (23925,111159,200406,276699,449200),
   (23925,126786,218019,288174,427973),
   (24378,307704,346844,442995,484754),
   (24378,323266,333286,433481,473768),
   (24492,173294,246629,298737,374057),
   (24492,195394,236745,315741,387717),
   (30067,114322,185076,277053,467159),
   (30067,117729,173959,282446,480676)]

end ThreeWeight.General.Clique32
