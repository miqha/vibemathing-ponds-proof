import FiveFinalTables
import FinalOpposite3AACCB
import FinalOpposite3ABABC
import FinalOpposite3ABACB
import FinalOpposite3ABACC
import FinalOpposite3ABBCA
import FinalOpposite3ABCCA
import FinalOpposite3ACABB
import FinalOpposite3ACACB
import FinalOpposite4AACBB
import FinalOpposite4AACBC
import FinalOpposite4ABABC
import FinalOpposite4ABACC
import FinalOpposite4ABBAC
import FinalOpposite4ABCAB
import FinalOpposite4ABCAC
import FinalOpposite4ACABB
import FinalOpposite4ACABC
import FinalOpposite4ACBAB
import FinalOpposite4ACCAB

namespace Ponds.FivePlayers.Final

theorem oppositeCases_excluded : ∀ c ∈ oppositeCases, Excluded c := by
  simp only [oppositeCases, List.forall_mem_cons]
  exact ⟨FinalOpposite3AACCB.excluded,
    FinalOpposite3ABABC.excluded,
    FinalOpposite3ABACB.excluded,
    FinalOpposite3ABACC.excluded,
    FinalOpposite3ABBCA.excluded,
    FinalOpposite3ABCCA.excluded,
    FinalOpposite3ACABB.excluded,
    FinalOpposite3ACACB.excluded,
    FinalOpposite4AACBB.excluded,
    FinalOpposite4AACBC.excluded,
    FinalOpposite4ABABC.excluded,
    FinalOpposite4ABACC.excluded,
    FinalOpposite4ABBAC.excluded,
    FinalOpposite4ABCAB.excluded,
    FinalOpposite4ABCAC.excluded,
    FinalOpposite4ACABB.excluded,
    FinalOpposite4ACABC.excluded,
    FinalOpposite4ACBAB.excluded,
    FinalOpposite4ACCAB.excluded,
    List.forall_mem_nil _⟩

end Ponds.FivePlayers.Final
