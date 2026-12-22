module
public import Dispatch
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Check
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
namespace cell0
open Grid
set_option maxHeartbeats 30000000
def A : List ℕ := [0,3,9,17]
def B : Pool := [[4,21,32,42],[4,22,32,41],[4,22,33,40],[4,22,34,43],[4,22,35,42]]
theorem B_ok : pool 0 [1,5,8,10] = B := by decide +kernel
def C : Pool := [[16,19,35,59],[16,19,39,63],[16,19,47,55],[16,23,39,59],[16,23,47,51],[16,31,47,59]]
theorem C_ok : pool 1 [4,7,11,15] = C := by decide +kernel
def D : Pool := [[4,8,11,28],[4,8,43,60],[4,8,59,44],[4,24,59,60],[4,40,43,28],[4,56,59,28]]
theorem D_ok : pool 2 [4,8,11,12] = D := by decide +kernel
def ts0 : List Test := [
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 28,
  .cut 28,
  .cut 17,
  .cut 36,
  .cut 28,
  .cut 36,
  .cut 32,
  .cut 36,
  .cut 17,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 32,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 17,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 36,
  .cut 36,
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 17,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10]
theorem check0 : sweep 1 (combine A [[4,21,32,42]] C D) ts0 = true := by decide +kernel
theorem ok0 : Safe 1 A [[4,21,32,42]] C D := sweep_sound check0
def ts1 : List Test := [
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 28,
  .cut 28,
  .cut 18,
  .cut 36,
  .cut 28,
  .cut 36,
  .cut 32,
  .cut 36,
  .cut 18,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 32,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 18,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 36,
  .cut 36,
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9]
theorem check1 : sweep 1 (combine A [[4,22,32,41]] C D) ts1 = true := by decide +kernel
theorem ok1 : Safe 1 A [[4,22,32,41]] C D := sweep_sound check1
def ts2 : List Test := [
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 28,
  .cut 28,
  .cut 18,
  .cut 36,
  .cut 28,
  .cut 36,
  .cut 32,
  .cut 36,
  .cut 18,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 36,
  .cut 36]
theorem check2 : sweep 1 (combine A [[4,22,33,40]] C D) ts2 = true := by decide +kernel
theorem ok2 : Safe 1 A [[4,22,33,40]] C D := sweep_sound check2
def ts3 : List Test := [
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 28,
  .cut 28,
  .cut 36,
  .cut 36,
  .cut 28,
  .cut 36,
  .cut 32,
  .cut 36,
  .cut 36,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 32,
  .cut 50,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 36,
  .cut 36,
  .cut 32,
  .cut 50,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9]
theorem check3 : sweep 1 (combine A [[4,22,34,43]] C D) ts3 = true := by decide +kernel
theorem ok3 : Safe 1 A [[4,22,34,43]] C D := sweep_sound check3
def ts4 : List Test := [
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 28,
  .cut 28,
  .cut 36,
  .cut 36,
  .cut 28,
  .cut 36,
  .cut 32,
  .cut 36,
  .cut 36,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 32,
  .cut 50,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 32,
  .cut 50,
  .cut 60,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 36,
  .cut 36]
theorem check4 : sweep 1 (combine A [[4,22,35,42]] C D) ts4 = true := by decide +kernel
theorem ok4 : Safe 1 A [[4,22,35,42]] C D := sweep_sound check4
theorem all_ok : Safe 1 A B C D :=
  safe_append ok0 (safe_append ok1 (safe_append ok2 (safe_append ok3 (ok4))))
theorem closed : chartScope 1 [0,3,9,17] ([1,5,8,10],[4,7,11,15],[4,8,11,12]) := by
  apply safe_chart (by decide) (by decide)
  change Safe 1 A (pool 0 [1,5,8,10]) (pool 1 [4,7,11,15]) (pool 2 [4,8,11,12])
  rw [B_ok,C_ok,D_ok]
  exact all_ok
end cell0

end ThreeWeight.Unrestricted.Joint.Check
