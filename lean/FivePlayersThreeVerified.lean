import FiveThreeFull
import FiveTripleVerified
import FiveFinalCoverage
import FiveFinalLow
import FiveFinalOpposite
import FiveFinalReturn
import FiveFinalChange

namespace Ponds

open FivePlayers.Final

theorem fivePlayersThreeResources : FivePlayersThreeResources :=
  FivePlayers.five_after_restricted
    (finite_coverage (fun _ => FinalAAABC.excluded) lowCases_excluded
      oppositeCases_excluded returnCases_excluded changeCases_excluded)

end Ponds
