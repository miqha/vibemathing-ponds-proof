import FiveOneFull
import FiveMenu00111
import FiveMenu00113
import FiveMenu00123

namespace Ponds.Menus

theorem five_bound_two : FiveBound 2 := by
  intro c hc hl
  rcases le_or_gt (full (rows c)).card 1 with hm | hm
  · exact five_bound_one c hc hm
  simp only [fiveTemplates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)
  · exact FiveLog.Menu00123.excluded
  · exact FiveLog.Menu00113.excluded
  · exact FiveLog.Menu00111.excluded
  all_goals exact absurd hl (by decide)

end Ponds.Menus

namespace Ponds

theorem fivePlayersTwoFull : Menus.UpTo 5 0 2 :=
  Menus.five_up_to (by decide) Menus.five_bound_two

end Ponds
