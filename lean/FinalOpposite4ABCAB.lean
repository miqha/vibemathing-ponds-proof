import FinalOpposite4ABCABReplay

namespace Ponds.FivePlayers.Final.FinalOpposite4ABCAB

open Ponds.Menus.FiveLog (Catalogue)

theorem excluded : Excluded config := by
  intro g h
  have hx := scene_satisfies h
  exact replay.sound (Catalogue.valuation catalogue (point g 1))
    (fun i cl _ hc => initial_sound catalogue (sceneRules config) (part := inputPart) hx i cl hc)
    (fun {_ _} hc => Catalogue.arithmetic_holds catalogue _ hc)
    (fun i hi => allChecked i (Nat.zero_le i) hi) 56576 (by decide) emptyLast

end Ponds.FivePlayers.Final.FinalOpposite4ABCAB
