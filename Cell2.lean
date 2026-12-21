module
public import Dispatch
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Check
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
namespace cell2
open Grid
set_option maxHeartbeats 30000000
def A : List ℕ := [0,15,29,33]
def B : Pool := [[8,48,54,61],[8,48,55,60],[8,49,55,61],[8,50,52,61],[8,50,53,60],[8,50,55,62]]
theorem B_ok : pool 0 [2,12,13,15] = B := by decide +kernel
def C : Pool := [[1,13,2,61],[1,13,6,57],[1,13,10,53],[1,13,14,49]]
theorem C_ok : pool 1 [1,1,2,13] = C := by decide +kernel
def D : Pool := [[2,5,26,46],[2,5,58,14],[2,21,26,62],[2,21,42,14],[2,21,58,30],[2,37,26,14]]
theorem D_ok : pool 2 [2,5,10,14] = D := by decide +kernel
def ts0 : List Test := [
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12]
theorem check0 : sweep 1 (combine A [[8,48,54,61]] C D) ts0 = true := by decide +kernel
theorem ok0 : Safe 1 A [[8,48,54,61]] C D := sweep_sound check0
def ts1 : List Test := [
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3]
theorem check1 : sweep 1 (combine A [[8,48,55,60]] C D) ts1 = true := by decide +kernel
theorem ok1 : Safe 1 A [[8,48,55,60]] C D := sweep_sound check1
def ts2 : List Test := [
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 48,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 17,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 33,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 48,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 17,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 33,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12]
theorem check2 : sweep 1 (combine A [[8,49,55,61]] C D) ts2 = true := by decide +kernel
theorem ok2 : Safe 1 A [[8,49,55,61]] C D := sweep_sound check2
def ts3 : List Test := [
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12]
theorem check3 : sweep 1 (combine A [[8,50,52,61]] C D) ts3 = true := by decide +kernel
theorem ok3 : Safe 1 A [[8,50,52,61]] C D := sweep_sound check3
def ts4 : List Test := [
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12]
theorem check4 : sweep 1 (combine A [[8,50,53,60]] C D) ts4 = true := by decide +kernel
theorem ok4 : Safe 1 A [[8,50,53,60]] C D := sweep_sound check4
def ts5 : List Test := [
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 48,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 18,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 34,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 48,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 18,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 34,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12]
theorem check5 : sweep 1 (combine A [[8,50,55,62]] C D) ts5 = true := by decide +kernel
theorem ok5 : Safe 1 A [[8,50,55,62]] C D := sweep_sound check5
theorem all_ok : Safe 1 A B C D :=
  safe_append ok0 (safe_append ok1 (safe_append ok2 (safe_append ok3 (safe_append ok4 (ok5)))))
theorem closed : chartScope 1 [0,15,29,33] ([2,12,13,15],[1,1,2,13],[2,5,10,14]) := by
  apply safe_chart (by decide) (by decide)
  change Safe 1 A (pool 0 [2,12,13,15]) (pool 1 [1,1,2,13]) (pool 2 [2,5,10,14])
  rw [B_ok,C_ok,D_ok]
  exact all_ok
end cell2

end ThreeWeight.Unrestricted.Joint.Check
