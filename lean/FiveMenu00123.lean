import Menu00123Replay
import FivePlayersFinite

namespace Ponds.Menus.FiveLog.Menu00123

theorem excluded : Excludes 0 codes := by
  intro g ord obs
  have hx := necessary_of_obstruction ord obs
  exact replay.sound (Catalogue.valuation catalogue (coordinates g))
    (fun i cl _ hc => initial_sound (part := inputPart) hx i cl hc)
    (fun {_ _} hc => Catalogue.arithmetic_holds catalogue _ hc)
    (fun i hi => allChecked i (Nat.zero_le i) hi) 56118 (by decide) emptyLast

end Ponds.Menus.FiveLog.Menu00123
