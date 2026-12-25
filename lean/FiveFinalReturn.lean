import FiveFinalTables
import FinalSolo3
import FinalDuel3BAACB
import FinalDuel3BABCB
import FinalDuel3BACCB
import FinalDuel3BCAAB
import FinalDuel3BCABA
import FinalDuel3BCABB
import FinalDuel3BCACB
import FinalDuel3BCBBA
import FinalDuel3BCBCA
import FinalSolo4
import FinalDuel4BACAB
import FinalDuel4BACBB
import FinalDuel4BACBC
import FinalDuel4BCAAB
import FinalDuel4BCABB
import FinalDuel4BCABC
import FinalDuel4BCBAA
import FinalDuel4BCBAB
import FinalDuel4BCBAC
import FinalDuel4BCCAB

namespace Ponds.FivePlayers.Final

theorem returnCases_excluded : ∀ c ∈ returnCases, Excluded c := by
  simp only [returnCases, List.forall_mem_cons]
  exact ⟨FinalSolo3.excluded,
    FinalDuel3BAACB.excluded,
    FinalDuel3BABCB.excluded,
    FinalDuel3BACCB.excluded,
    FinalDuel3BCAAB.excluded,
    FinalDuel3BCABA.excluded,
    FinalDuel3BCABB.excluded,
    FinalDuel3BCACB.excluded,
    FinalDuel3BCBBA.excluded,
    FinalDuel3BCBCA.excluded,
    FinalSolo4.excluded,
    FinalDuel4BACAB.excluded,
    FinalDuel4BACBB.excluded,
    FinalDuel4BACBC.excluded,
    FinalDuel4BCAAB.excluded,
    FinalDuel4BCABB.excluded,
    FinalDuel4BCABC.excluded,
    FinalDuel4BCBAA.excluded,
    FinalDuel4BCBAB.excluded,
    FinalDuel4BCBAC.excluded,
    FinalDuel4BCCAB.excluded,
    List.forall_mem_nil _⟩

end Ponds.FivePlayers.Final
