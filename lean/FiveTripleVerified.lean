import FinalAAABCReplay

/-! In a full obstruction every pinned response on A has exactly
one partner. A three-player group would give the checked AAABC branch. -/

namespace Ponds.FivePlayers.Final

open Ponds.Menus.FiveLog (Catalogue)

theorem FinalAAABC.excluded {g : Game 5 3} (t : Triple g) : False := by
  have hx := triple_satisfies t
  exact FinalAAABC.replay.sound (Catalogue.valuation FinalAAABC.catalogue (point g (unitValue true)))
    (fun i cl _ hc => initial_sound FinalAAABC.catalogue tripleRules
      (part := FinalAAABC.inputPart) hx i cl hc)
    (fun {_ _} hc => Catalogue.arithmetic_holds FinalAAABC.catalogue _ hc)
    (fun i hi => FinalAAABC.allChecked i (Nat.zero_le i) hi) 9874 (by decide) FinalAAABC.emptyLast

theorem pair_only {g : Game 5 3} (h : FinalObstruction g) {p : Profile}
    (hp : PinnedAnswer g 0 p) : PairShape p := by
  rcases response_shapes h.ordered (responses_of_pins h.pin) hp with ht | pair
  · obtain ⟨game, t⟩ := triple_reduction h hp ht
    exact (FinalAAABC.excluded t).elim
  · exact pair

end Ponds.FivePlayers.Final
