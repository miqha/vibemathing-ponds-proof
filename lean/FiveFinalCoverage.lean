import FiveFinalLowCoverage
import FiveFinalOppositeCoverage
import FiveFinalReturnCoverage
import FiveFinalChangeCoverage

/-! Conditional coverage proof, independent of all replay tables of
arithmetic and logical steps. The only premises are the triple exclusion
and exclusion of the four explicit lists of scenes. -/

namespace Ponds.FivePlayers.Final

theorem finite_coverage (tripleCase : ∀ g, Triple g → False)
    (low : ∀ c ∈ lowCases, Excluded c)
    (opposite : ∀ c ∈ oppositeCases, Excluded c)
    (ret : ∀ c ∈ returnCases, Excluded c)
    (change : ∀ c ∈ changeCases, Excluded c) :
    ∀ g, FinalObstruction g → False := by
  intro g h
  rcases h.remaining with ⟨p, hp, shape⟩ | ⟨pairs, small | ⟨wide, _, x, y, order, options⟩⟩
  · obtain ⟨game, t⟩ := triple_reduction h hp shape
    exact tripleCase game t
  · exact low_covered low h pairs small
  have perm : ∃ r : Resources, r 0 = 0 ∧ r 1 = x ∧ r 2 = y := by
    rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Equiv.refl _, rfl, rfl, rfl⟩
    · exact ⟨Equiv.swap 1 2, by decide, by decide, by decide⟩
  obtain ⟨r, hr, hx, hy⟩ := perm
  rw [← hx, ← hy] at options
  rcases options with ho | hrtn | hc
  · exact opposite_covered opposite h pairs wide hr ho
  · exact return_covered ret h pairs wide hr hrtn
  · exact change_covered change h pairs wide hr hc

end Ponds.FivePlayers.Final
