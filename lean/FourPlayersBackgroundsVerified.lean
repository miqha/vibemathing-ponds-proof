import FourThreeFull
import Menu0000Replay

/-! The remaining template has four full menus. The induction then gives
equilibria for all four-player menus. Pinning one of five players transfers
the result to the original game with the pinned player's weight as background. -/

namespace Ponds.Menus

namespace Log

theorem Menu0000.excluded {bg : Resource → ℝ} (hb : ∀ j, 0 < bg j) :
    Excludes bg Menu0000.codes := by
  intro g ord obs
  have hx := necessary_of_obstruction hb ord obs
  exact Menu0000.replay.sound (Catalogue.valuation Menu0000.catalogue (coordinates g bg))
    (fun i cl _ hc => initial_sound (part := Menu0000.inputPart) hx i cl hc)
    (fun {_ _} hc => Catalogue.arithmetic_holds Menu0000.catalogue _ hc)
    (fun i hi => Menu0000.allChecked i (Nat.zero_le i) hi) 79808 (by decide) Menu0000.emptyLast

end Log

theorem four_cases : FivePlayers.FourCases := by
  intro bg hb c hc
  rcases le_or_gt (full (rows c)).card 3 with hl | hl
  · exact bound_three bg hb c hc hl
  simp only [fourTemplates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact Log.Menu0000.excluded hb

end Ponds.Menus

namespace Ponds

theorem fourPlayersWithBackgrounds : FivePlayers.FourWithBackgrounds :=
  FivePlayers.four_of_six_cases Menus.four_cases

theorem fivePlayersPinned : Menus.PinBase 5 0 :=
  FivePlayers.pin_five_of_four fourPlayersWithBackgrounds

namespace FivePlayers

theorem all_responses (g : Game 5 3) : Responses g :=
  exists_pinnedAnswer_of_four_with_backgrounds
    (fun game bg hb => fourPlayersWithBackgrounds game bg hb _ (fun _ => Finset.univ_nonempty)) g

theorem five_after_four (cases5 : FiveCases) (finalCases : ∀ g, FinalObstruction g → False) :
    FivePlayersThreeResources :=
  five_of_finite_exclusions Menus.four_cases cases5 finalCases

end FivePlayers
end Ponds
