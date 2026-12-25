import FourPlayersManyInputsVerified
import FourPlayersManyReplay

/-! The exact four-player result for every finite number of resources greater than three. -/

namespace Ponds.FourPlayersSystem

open Certificates

theorem fourFourNecessaryClausesUnsatisfiable :
    ¬∃ x : LinearData, NecessaryClauses x := by
  rintro ⟨x, h⟩
  let valuation := fun id : ℕ => evaluate x (fourFourForm id) ≤ 0
  have hinitial : ∀ i c, i < 601 → fourFourInputAt i = some c → c.Holds valuation :=
    fun i _ hi hc => fourFourInputAt_sound h i hi hc
  have harithmetic {c weights} (hc : checkFourFourArithmetic c weights = true) :
      c.Holds valuation :=
    affine_arithmetic_sound 0 fourFourArithmeticAtom fourFourForm fourFourSupport
      fourFourForm_eq_zero_of_not_mem_support valuation (coordinates x)
      (coordinates_zero x) (fun _ _ => Iff.rfl) hc
  exact replay.sound valuation hinitial (@harithmetic)
    (fun i hi => allChecked i (Nat.zero_le i) hi) 10987 (by decide) emptyLast

end Ponds.FourPlayersSystem

namespace Ponds

theorem fourPlayersManyResources : FourPlayersManyResources :=
  FourPlayersSystem.fourPlayersMany_of_unsatisfiable
    FourPlayersSystem.fourFourNecessaryClausesUnsatisfiable

end Ponds
