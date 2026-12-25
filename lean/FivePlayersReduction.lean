import ThreePlayersBackgroundsVerified
import FivePlayersResponses
import FivePlayersMenus

/-!
The two inductions and the final full-menu game of negative1215/all_five.md.
Only the four-player induction uses positive backgrounds. For five players
both the restricted and the final games have zero background.
-/

namespace Ponds.FivePlayers

open Finset Menus

def FourWithBackgrounds : Prop :=
  ∀ (g : Game 4 3) (bg : Fin 3 → ℝ), (∀ j, 0 ≤ bg j) →
    ∀ M : Menu 4, (∀ i, (M i).Nonempty) → g.HasRestrictedNash bg M

theorem four_of_menu_exclusions
    (binary : ∀ bg, (∀ j, 0 < bg j) → BinaryBase 4 bg)
    (exclude : ∀ bg, (∀ j, 0 < bg j) → Exclusions 4 bg 4) :
    FourWithBackgrounds := by
  apply Game.hasRestrictedNash_of_positive_fullMenus
  intro g bg hb
  have hnn := fun j => (hb j).le
  have base : PinBase 4 bg := fun game M h a hm => fourPlayersPinned game bg hnn M h a hm
  have all := by_full_count hnn base (binary bg hb) (exclude bg hb)
  exact all g _ (fun _ => univ_nonempty) (by simpa using (full (fun _ : Fin 4 => univ)).card_le_univ)

theorem pin_five_of_four (four : FourWithBackgrounds) : PinBase 5 0 := by
  intro g M h a hm
  apply (g.hasRestrictedNash_pin_iff 0 M h a).mpr
  exact four _ _ (g.pinBackground_nonneg _ (by simp) h a) _
    (fun i => hm _ (Fin.succAbove_ne h i))

theorem restricted_five_of_menu_exclusions (four : FourWithBackgrounds)
    (binary : BinaryBase 5 0) (exclude : Exclusions 5 0 3) : UpTo 5 0 3 :=
  by_full_count (by simp) (pin_five_of_four four) binary exclude

/-- All 15 pinning and 90 double-deletion conditions are imposed on the
game used for the case split. No premise about one deletion is needed. -/
structure FinalObstruction (g : Game 5 3) : Prop where
  ordered : OrderedFailure g
  general : g.GeneralPosition 0
  pin : Pins g 0 (fun _ => univ)
  two : TwoCuts g 0 (fun _ => univ)
  remaining : Remaining g

theorem responses_of_pins {g : Game 5 3} (hp : Pins g 0 (fun _ => univ)) :
    Responses g := by
  intro j
  obtain ⟨s, hw⟩ := hp 0 j (mem_univ j)
  exact ⟨s, (pinnedAnswer_iff_restrictedNash g j s).mpr
    ⟨hw.allowed, fun i k hk hne => (hw.stay i k hk hne).le⟩⟩

theorem general_ordered_failure (hn : ¬ FivePlayersThreeResources) :
    ∃ g, OrderedFailure g ∧ g.GeneralPosition 0 := by
  obtain ⟨g, hg, hr, hw, _⟩ := ordered_failure hn
  have fail : ¬ g.HasRestrictedNash 0 (fun _ => univ) :=
    fun ⟨s, hs⟩ => hg ⟨s, (g.restrictedNash_zero_fullMenu s).mp hs⟩
  obtain ⟨game, ⟨hno, hr', hw'⟩, gp⟩ :=
    g.exists_general_ordered_failure 0 (by simp) fail hr hw
  exact ⟨game, ⟨fun ⟨s, hs⟩ => hno ⟨s, (game.restrictedNash_zero_fullMenu s).mpr hs⟩,
    hr', hw', gp.weights⟩, gp⟩

theorem final_obstruction (four : FourWithBackgrounds) (restricted : UpTo 5 0 3)
    (hn : ¬ FivePlayersThreeResources) : ∃ g, FinalObstruction g := by
  obtain ⟨g, h, gp⟩ := general_ordered_failure hn
  have fail : ¬ g.HasRestrictedNash 0 (fun _ => univ) :=
    fun ⟨s, hs⟩ => h.1 ⟨s, (g.restrictedNash_zero_fullMenu s).mp hs⟩
  have pin := pins_of_base gp fail (fun _ => univ_nonempty) (pin_five_of_four four)
  refine ⟨g, h, gp, pin, ?_, remaining_of_failure h (responses_of_pins pin)⟩
  apply twoCuts_of_smaller gp fail (fun _ => univ_nonempty)
  intro M hm hc
  apply restricted g M hm
  simpa [full] using hc.le

/-- The outstanding inputs are the pair-menu cases, the finite exclusions
in the two inductions and the exclusions for the final configurations. -/
theorem five_of_menu_exclusions
    (binary4 : ∀ bg, (∀ j, 0 < bg j) → BinaryBase 4 bg)
    (exclude4 : ∀ bg, (∀ j, 0 < bg j) → Exclusions 4 bg 4)
    (binary5 : BinaryBase 5 0) (exclude5 : Exclusions 5 0 3)
    (finalCases : ∀ g, FinalObstruction g → False) :
    FivePlayersThreeResources := by
  have four := four_of_menu_exclusions binary4 exclude4
  have restricted := restricted_five_of_menu_exclusions four binary5 exclude5
  by_contra hn
  obtain ⟨g, h⟩ := final_obstruction four restricted hn
  exact finalCases g h

end Ponds.FivePlayers
