import FiveFinalTables
import FinalLow4
import FinalLow3

namespace Ponds.FivePlayers.Final

theorem lowCases_excluded : ∀ c ∈ lowCases, Excluded c := by
  simp only [lowCases, List.forall_mem_cons]
  exact ⟨FinalLow4.excluded,
    FinalLow3.excluded,
    List.forall_mem_nil _⟩

end Ponds.FivePlayers.Final
