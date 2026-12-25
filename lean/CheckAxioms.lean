import PondsProofs

-- Equal rewards tie even for different weights. Every destination is legal.
example (g : Ponds.Game 1 3) (heq : ∀ a b, g.reward a = g.reward b)
    (s : Fin 1 → Fin 3) :
    g.IsNash s ∧ ∀ i j, j ≠ s i → g.deviationPayoff s i j = g.payoff s i := by
  have tie (i : Fin 1) (j : Fin 3) (hj : j ≠ s i) :
      g.deviationPayoff s i j = g.payoff s i := by
    have empty (k : Fin 1) : s k ≠ j := by
      rw [Subsingleton.elim k i]
      exact hj.symm
    rw [g.deviationPayoff_of_empty s i j empty,
      Ponds.payoff_of_only_user g s i (fun k _ => Subsingleton.elim k i)]
    exact heq _ _
  exact ⟨fun i j hj => (tie i j hj).le, tie⟩

#print axioms Ponds.Game.payoff_update
#print axioms Ponds.Game.isNash_iff_updates
#print axioms Ponds.Game.deviationPayoff_of_empty
#print axioms Ponds.Game.isNash_iff_cross
#print axioms Ponds.Certificates.indexed_trace_sound
#print axioms Ponds.Certificates.BitReplay.Proof.sound
#print axioms Ponds.FourPlayersThree.fourPlayersThreeResources_of_certificate
#print axioms Ponds.FourPlayersThree.InputGroup.sound
#print axioms Ponds.FivePlayers.exists_nash_of_last_exclusions
#print axioms Ponds.FivePlayers.exists_pinnedAnswer_of_four_with_backgrounds
#print axioms Ponds.Game.hasRestrictedNash_pin_iff
#print axioms Ponds.Game.hasRestrictedNash_of_positive_fullMenus
#print axioms Ponds.Game.improves_deleted_action
#print axioms Ponds.FivePlayers.nash_of_empty_third
#print axioms Ponds.FivePlayers.pinned_occupied_at_max
#print axioms Ponds.FivePlayers.ordered_failure
#print axioms Ponds.FivePlayers.response_shapes
#print axioms Ponds.FivePlayers.above_half
#print axioms Ponds.FivePlayers.remaining_of_failure
#print axioms Ponds.FivePlayers.five_of_response_exclusions
#print axioms Ponds.FourPlayersSystem.fourPlayersMany_of_unsatisfiable
#print axioms Ponds.FourPlayersSystem.relevantProfiles_card
#print axioms Ponds.FourPlayersSystem.admissibleMoves_card
#print axioms Ponds.FourPlayersSystem.matched_input_holds
