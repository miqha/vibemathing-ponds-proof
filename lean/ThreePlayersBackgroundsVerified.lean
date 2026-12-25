import FivePlayersThreeReplay
import FivePlayersBackgroundLimits
import FivePlayersGeneric

/-! Equilibrium with three free players, the base case of experiments/negative1215/all_five.md. -/

namespace Ponds.FivePlayers.ThreeCertificate

theorem impossible (x : Point) (h : Necessary x) : False :=
  replay.sound (valuation x) (fun i c _ hc => initial_sound h i c hc)
    (fun {_ _} hc => arithmetic_holds x hc)
    (fun i hi => allChecked i (Nat.zero_le i) hi) 5618 (by decide) emptyLast

theorem positive_full (g : Game 3 3) (bg : Fin 3 → ℝ) (hb : ∀ j, 0 < bg j) :
    g.HasRestrictedNash bg (fun _ => Finset.univ) := by
  by_contra hn
  obtain ⟨game, q, hno, hr, hw, hd⟩ :=
    g.exists_ordered_background_failure bg (fun j => (hb j).le) hn
  exact impossible _ (necessary_of_ordered game (bg ∘ q) (fun j => hb (q j)) hr hw hd hno)

end Ponds.FivePlayers.ThreeCertificate

namespace Ponds

theorem threePlayersWithBackgrounds (g : Game 3 3) (bg : Fin 3 → ℝ)
    (hb : ∀ j, 0 ≤ bg j) (menu : Fin 3 → Finset (Fin 3)) (hm : ∀ i, (menu i).Nonempty) :
    g.HasRestrictedNash bg menu :=
  Game.hasRestrictedNash_of_positive_fullMenus FivePlayers.ThreeCertificate.positive_full
    g bg hb menu hm

/-- Pinning one of four free players allows arbitrary nonempty menus on the other three. -/
theorem fourPlayersPinned (g : Game 4 3) (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j)
    (menu : Fin 4 → Finset (Fin 3)) (h : Fin 4) (a : Fin 3)
    (hm : ∀ i, i ≠ h → (menu i).Nonempty) :
    g.HasRestrictedNash bg (Function.update menu h {a}) := by
  apply (g.hasRestrictedNash_pin_iff bg menu h a).mpr
  exact threePlayersWithBackgrounds _ _ (g.pinBackground_nonneg bg hb h a) _
    (fun i => hm _ (Fin.succAbove_ne h i))

end Ponds
