module
public import Rebuild32Cells

/-! Transfer exact incidence through the certified intersection mask. -/
@[expose] public section
namespace ThreeWeight.General.Rebuild32.Q2
open Finset Sep32 Sharp32 Mass32
open Odd32 (I idx)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192


theorem equivalence {C : Space 32} {m : I → ℕ} {l q : ℕ}
    (w : Words C l q) (b : bitSpec m l q) (k : Module.finrank (ZMod 2) C = 10)
    (s : Finset I) (hs : s.Nonempty) :
    matchesTwo m (2^1024-1) s ↔ incidence C s := by
  have law := active_iff w b s hs
  change ExactlyTwo (active m s) ↔ ExactlyTwo (target C s)
  constructor
  · apply two_image (decode l q) (fun t h => ((law t).mp h).2)
      (fun i j hi hj => distinct_bits w k ((law i).mp hi).1 ((law j).mp hj).1)
    rintro x r
    obtain ⟨i,hi,rfl⟩ := decode_all w _ r.1.1
    exact ⟨i,(law _).mpr ⟨hi,r⟩,rfl⟩
  rintro ⟨u,v,ne,f⟩
  have gu := (f u).mpr (Or.inl rfl)
  have gv := (f v).mpr (Or.inr rfl)
  obtain ⟨i,hi,rfl⟩ := decode_all w _ gu.1.1
  obtain ⟨j,hj,rfl⟩ := decode_all w _ gv.1.1
  refine ⟨i,j,fun e => ne (congrArg (decode l q) e),fun t => ?_⟩
  constructor
  · intro r
    obtain ⟨ht,tg⟩ := (law _).mp r
    exact ((f _).mp tg).imp (distinct_bits w k ht hi) (distinct_bits w k ht hj)
  rintro (rfl|rfl)
  · exact (law _).mpr ⟨hi,gu⟩
  exact (law _).mpr ⟨hj,gv⟩

theorem compute {C : Space 32} {m : I → ℕ} {l q : ℕ}
    (k : Module.finrank (ZMod 2) C = 10) (w : Words C l q) (b : bitSpec m l q) :
    statistic C = tally m 32 4 (2^1024-1) := by
  have hh : positions 32 = univ := by ext; simp [positions]
  rw [tally_eq m 32 le_rfl,hh,statistic]
  congr 1
  apply filter_congr
  intro s h
  have n : s.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp h).2];decide)
  exact (equivalence w b k s n).symm

end
end ThreeWeight.General.Rebuild32.Q2
