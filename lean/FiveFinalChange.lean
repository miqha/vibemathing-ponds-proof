import FiveFinalTables
import FinalChange3BAACA
import FinalChange3BAACB
import FinalChange3BABCA
import FinalChange3BABCB
import FinalChange3BACCA
import FinalChange3BACCB
import FinalChange3BBAAC
import FinalChange3BBACA
import FinalChange3BCAAA
import FinalChange3BCAAB
import FinalChange3BCABA
import FinalChange3BCABB
import FinalChange3BCACA
import FinalChange3BCACB
import FinalChange3BCBBA
import FinalChange3BCBCA
import FinalChange3BCCCA
import FinalChange4BAAAC
import FinalChange4BABAC
import FinalChange4BACAA
import FinalChange4BACAB
import FinalChange4BACAC
import FinalChange4BACBB
import FinalChange4BACBC
import FinalChange4BBAAC
import FinalChange4BBCAA
import FinalChange4BCAAA
import FinalChange4BCAAB
import FinalChange4BCAAC
import FinalChange4BCABB
import FinalChange4BCABC
import FinalChange4BCBAA
import FinalChange4BCBAB
import FinalChange4BCBAC
import FinalChange4BCCAA
import FinalChange4BCCAB
import FinalChange4BCCAC

namespace Ponds.FivePlayers.Final

theorem changeCases_excluded : ∀ c ∈ changeCases, Excluded c := by
  simp only [changeCases, List.forall_mem_cons]
  exact ⟨FinalChange3BAACA.excluded,
    FinalChange3BAACB.excluded,
    FinalChange3BABCA.excluded,
    FinalChange3BABCB.excluded,
    FinalChange3BACCA.excluded,
    FinalChange3BACCB.excluded,
    FinalChange3BBAAC.excluded,
    FinalChange3BBACA.excluded,
    FinalChange3BCAAA.excluded,
    FinalChange3BCAAB.excluded,
    FinalChange3BCABA.excluded,
    FinalChange3BCABB.excluded,
    FinalChange3BCACA.excluded,
    FinalChange3BCACB.excluded,
    FinalChange3BCBBA.excluded,
    FinalChange3BCBCA.excluded,
    FinalChange3BCCCA.excluded,
    FinalChange4BAAAC.excluded,
    FinalChange4BABAC.excluded,
    FinalChange4BACAA.excluded,
    FinalChange4BACAB.excluded,
    FinalChange4BACAC.excluded,
    FinalChange4BACBB.excluded,
    FinalChange4BACBC.excluded,
    FinalChange4BBAAC.excluded,
    FinalChange4BBCAA.excluded,
    FinalChange4BCAAA.excluded,
    FinalChange4BCAAB.excluded,
    FinalChange4BCAAC.excluded,
    FinalChange4BCABB.excluded,
    FinalChange4BCABC.excluded,
    FinalChange4BCBAA.excluded,
    FinalChange4BCBAB.excluded,
    FinalChange4BCBAC.excluded,
    FinalChange4BCCAA.excluded,
    FinalChange4BCCAB.excluded,
    FinalChange4BCCAC.excluded,
    List.forall_mem_nil _⟩

end Ponds.FivePlayers.Final
