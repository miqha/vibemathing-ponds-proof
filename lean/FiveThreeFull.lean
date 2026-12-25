import FiveTwoFull
import FiveMenu00011
import FiveMenu00013

/-! The double deletion used in the full game reduces the number of full
menus to three. Both deletions take place in the same game. -/

namespace Ponds.Menus

theorem five_cases : FivePlayers.FiveCases := by
  intro c hc
  rcases le_or_gt (full (rows c)).card 2 with hl | hl
  · exact five_bound_two c hc hl
  simp only [fiveTemplates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact FiveLog.Menu00011.excluded
  · exact FiveLog.Menu00013.excluded

end Ponds.Menus

namespace Ponds

theorem fivePlayersThreeFull : Menus.UpTo 5 0 3 :=
  FivePlayers.restricted_five_of_eight_cases fourPlayersWithBackgrounds Menus.five_cases

namespace FivePlayers

theorem full_obstruction (hn : ¬ FivePlayersThreeResources) :
    ∃ g, FinalObstruction g :=
  final_obstruction fourPlayersWithBackgrounds fivePlayersThreeFull hn

theorem five_after_restricted (finalCases : ∀ g, FinalObstruction g → False) :
    FivePlayersThreeResources := by
  by_contra hn
  obtain ⟨g, h⟩ := full_obstruction hn
  exact finalCases g h

end FivePlayers
end Ponds
