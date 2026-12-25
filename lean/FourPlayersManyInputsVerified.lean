import FourPlayersManyInputData

/-! Kernel verification of the full 601-clause input binding. -/

namespace Ponds.FourPlayersSystem

open Certificates

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem fourFourInputsChecked (b : ℕ) (hb : b < 31) : fourFourInputBlockCheck b = true := by
  interval_cases b <;> decide +kernel

theorem fourFourInputAt_sound {x : LinearData} (h : NecessaryClauses x)
    (i : ℕ) (hi : i < 601) {clause : Clause} (hclause : fourFourInputAt i = some clause) :
    clause.Holds (fun id => evaluate x (fourFourForm id) ≤ 0) :=
  fourFourInput_sound h fourFourInputsChecked i hi hclause

end Ponds.FourPlayersSystem
