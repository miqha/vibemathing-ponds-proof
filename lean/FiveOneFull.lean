import FourPlayersBackgroundsVerified
import FiveMenu01113
import FiveMenu01123
import FiveMenu01133

/-! Restricted menus of five players on three resources, with no background. -/

namespace Ponds.Menus

def FiveBound (limit : ℕ) : Prop :=
  ∀ c ∈ fiveTemplates, (full (rows c)).card ≤ limit → Excludes 0 c

theorem five_up_to {limit : ℕ} (le : limit ≤ 3) (certs : FiveBound limit) :
    UpTo 5 0 limit := by
  apply by_full_count (by simp) fivePlayersPinned (pairMenus 5 0 (by simp))
  intro g M hl h
  obtain ⟨q, game, c, obs, he, hc, ha, ord⟩ := sort_obstruction h
  have bound := he.trans_le hl
  rcases five_cover c hc ha obs.someFull (bound.trans le) with rfl | mem
  · exact private_case_excluded (by intro j; exact le_rfl) obs
  · exact certs c mem bound game ord obs

theorem five_bound_one : FiveBound 1 := by
  intro c hc hl
  simp only [fiveTemplates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiveLog.Menu01123.excluded
  · exact FiveLog.Menu01133.excluded
  · exact FiveLog.Menu01113.excluded
  all_goals exact absurd hl (by decide)

end Ponds.Menus

namespace Ponds

theorem fivePlayersOneFull : Menus.UpTo 5 0 1 :=
  Menus.five_up_to (by decide) Menus.five_bound_one

end Ponds
