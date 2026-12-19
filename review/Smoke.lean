import WPP
/- An executable test. The four input arrays are transcribed from Section 6.
This test is separate from the proof. -/
open WPP WPP.IntSearch
namespace Smoke
def flow : Fin 10 → ℤ := ![0,0,2,2,2,2,1,1,1,1]
def signs : Fin 10 → ℤ := ![1,1,0,1,0,1,0,0,0,0]
def data : Table (Fin 10) 1 where
  D := 1
  a := ![1,1,0,0,0,0,0,0,1,1]
  b := ![1,1,3,3,3,3,3,3,3,3]
  flow := flow
  point _ := flow
  signs _ i _ := signs i

def run : IO Unit := do
  let xs := pairs 1
  let h : xs ≠ [] := List.ne_nil_of_mem (pairs_all (0,fun _ => true))
  let (r,n) := IntSearch.choose (score data) xs h
  let nums := (List.finRange 10).map (numerator data r)
  let pos := (List.finRange 11).all r.2
  let s := score data r
  IO.println s!"Evaluations = {n}, all positive = {pos}, integer score = {s}, scale = 106"
  IO.println s!"Numerators over 53 = {nums}"
  unless n == 2048 && pos && s == 596 && nums == [11,11,108,119,108,119,54,54,54,54] do
    throw <| IO.userError "Unexpected Section 6 perturbation search"
end Smoke
def main : IO Unit := Smoke.run
