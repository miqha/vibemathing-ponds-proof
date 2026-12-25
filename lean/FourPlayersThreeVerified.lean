import FourPlayersThreeInputData
import FourPlayersThreeReplay

/-! The exact four-player, three-resource result in the complete-menu model. -/

namespace Ponds.FourPlayersThree

open Certificates

theorem certificateChecked : CertificateClaim := by
  intro p Y h
  have hinit : ∀ i c, i < 1443 →
      initialClauseAt i = some c → c.Holds (certificateValuation p Y) :=
    fun _ c _ hc => initialClauses_sound h c (initialClauseAt_mem hc)
  have harith {c weights} (hc : checkTraceArithmetic c weights = true) :
      c.Holds (certificateValuation p Y) :=
    arithmetic_sound arithmeticAtom atomForm (certificateValuation p Y) (coordinates p Y)
      (fun a ha => certificateValuation_arithmetic p Y (id := a) ha) (arithmeticCheck_of_sparse
        atomForm_eq_zero_of_not_mem_support hc)
  exact replay.sound (certificateValuation p Y) hinit (@harith)
    (fun i hi => allChecked i (Nat.zero_le i) hi) 11076 (by decide) emptyLast

end Ponds.FourPlayersThree

namespace Ponds

theorem fourPlayersThreeResources : FourPlayersThreeResources :=
  FourPlayersThree.fourPlayersThreeResources_of_certificate FourPlayersThree.certificateChecked

end Ponds
