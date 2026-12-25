import FourTwoFull
import Menu0001Replay

/-! Four free players with at most three full menus on three resources. -/

namespace Ponds.Menus

namespace Log

theorem Menu0001.excluded {bg : Resource → ℝ} (hb : ∀ j, 0 < bg j) :
    Excludes bg Menu0001.codes := by
  intro g ord obs
  have hx := necessary_of_obstruction hb ord obs
  exact Menu0001.replay.sound (Catalogue.valuation Menu0001.catalogue (coordinates g bg))
    (fun i cl _ hc => initial_sound (part := Menu0001.inputPart) hx i cl hc)
    (fun {_ _} hc => Catalogue.arithmetic_holds Menu0001.catalogue _ hc)
    (fun i hi => Menu0001.allChecked i (Nat.zero_le i) hi) 26071 (by decide) Menu0001.emptyLast

end Log

theorem bound_three : FourBound 3 := by
  intro bg hb c hc hl
  rcases le_or_gt (full (rows c)).card 2 with hm | hm
  · exact bound_two bg hb c hc hm
  simp only [fourTemplates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact Log.Menu0001.excluded hb
  · exact absurd hl (by decide)

end Ponds.Menus

namespace Ponds

theorem fourPlayersThreeFull (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j) :
    Menus.UpTo 4 bg 3 := Menus.four_up_to Menus.bound_three bg hb

end Ponds
