import FourOneFull
import Menu0013Replay
import Menu0011Replay

/-! Four free players with at most two full menus on three resources. -/

namespace Ponds.Menus

namespace Log

theorem Menu0013.excluded {bg : Resource → ℝ} (hb : ∀ j, 0 < bg j) :
    Excludes bg Menu0013.codes := by
  intro g ord obs
  have hx := necessary_of_obstruction hb ord obs
  exact Menu0013.replay.sound (Catalogue.valuation Menu0013.catalogue (coordinates g bg))
    (fun i cl _ hc => initial_sound (part := Menu0013.inputPart) hx i cl hc)
    (fun {_ _} hc => Catalogue.arithmetic_holds Menu0013.catalogue _ hc)
    (fun i hi => Menu0013.allChecked i (Nat.zero_le i) hi) 9896 (by decide) Menu0013.emptyLast

theorem Menu0011.excluded {bg : Resource → ℝ} (hb : ∀ j, 0 < bg j) :
    Excludes bg Menu0011.codes := by
  intro g ord obs
  have hx := necessary_of_obstruction hb ord obs
  exact Menu0011.replay.sound (Catalogue.valuation Menu0011.catalogue (coordinates g bg))
    (fun i cl _ hc => initial_sound (part := Menu0011.inputPart) hx i cl hc)
    (fun {_ _} hc => Catalogue.arithmetic_holds Menu0011.catalogue _ hc)
    (fun i hi => Menu0011.allChecked i (Nat.zero_le i) hi) 8423 (by decide) Menu0011.emptyLast

end Log

theorem bound_two : FourBound 2 := by
  intro bg hb c hc hl
  rcases le_or_gt (full (rows c)).card 1 with hm | hm
  · exact bound_one bg hb c hc hm
  simp only [fourTemplates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact Log.Menu0013.excluded hb
  · exact Log.Menu0011.excluded hb
  all_goals exact absurd hl (by decide)

end Ponds.Menus

namespace Ponds

theorem fourPlayersTwoFull (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j) :
    Menus.UpTo 4 bg 2 := Menus.four_up_to Menus.bound_two bg hb

end Ponds
