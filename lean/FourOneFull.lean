import FivePlayersFinite
import Menu0123Replay
import Menu0113Replay

/-! Four free players, at most one full menu, and nonnegative backgrounds. -/

namespace Ponds.Menus

open Filter Topology

namespace Log

theorem Menu0123.excluded {bg : Resource → ℝ} (hb : ∀ j, 0 < bg j) :
    Excludes bg Menu0123.codes := by
  intro g ord obs
  have hx := necessary_of_obstruction hb ord obs
  exact Menu0123.replay.sound (Catalogue.valuation Menu0123.catalogue (coordinates g bg))
    (fun i cl _ hc => initial_sound (part := Menu0123.inputPart) hx i cl hc)
    (fun {_ _} hc => Catalogue.arithmetic_holds Menu0123.catalogue _ hc)
    (fun i hi => Menu0123.allChecked i (Nat.zero_le i) hi) 4027 (by decide) Menu0123.emptyLast

theorem Menu0113.excluded {bg : Resource → ℝ} (hb : ∀ j, 0 < bg j) :
    Excludes bg Menu0113.codes := by
  intro g ord obs
  have hx := necessary_of_obstruction hb ord obs
  exact Menu0113.replay.sound (Catalogue.valuation Menu0113.catalogue (coordinates g bg))
    (fun i cl _ hc => initial_sound (part := Menu0113.inputPart) hx i cl hc)
    (fun {_ _} hc => Catalogue.arithmetic_holds Menu0113.catalogue _ hc)
    (fun i hi => Menu0113.allChecked i (Nat.zero_le i) hi) 4868 (by decide) Menu0113.emptyLast

end Log

/-- Preserve the bound on the number of full menus when lowering a positive
background to a nonnegative one. Keep the menu fixed throughout. -/
theorem upTo_nonnegative {n limit : ℕ}
    (positive : ∀ b, (∀ j, 0 < b j) → UpTo n b limit)
    (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j) : UpTo n bg limit := by
  intro g M hm hc
  by_contra hn
  let shift (ε : ℝ) (j : Fin 3) := bg j + ε
  have pos (ε : ℝ) (he : 0 < ε) (j) : 0 < shift ε j := add_pos_of_nonneg_of_pos (hb j) he
  have fails (s : Fin n → Fin 3) : ∀ᶠ ε : ℝ in 𝓝 0, 0 < ε → ¬g.RestrictedNash (shift ε) M s := by
    by_cases hs : ∀ i, s i ∈ M i
    · have h : ¬ ∀ i j, j ∈ M i → j ≠ s i →
          (g.reward j * g.weight i j) * (bg (s i) + g.load s (s i)) ≤
            (g.reward (s i) * g.weight i (s i)) * (bg j + g.load s j + g.weight i j) :=
        fun all => hn ⟨s, (g.restrictedNash_iff_cross bg hb M s).mpr ⟨hs, all⟩⟩
      push_neg at h
      obtain ⟨i, j, hj, hne, hlt⟩ := h
      let lhs (ε : ℝ) := (g.reward j * g.weight i j) * (shift ε (s i) + g.load s (s i))
      let rhs (ε : ℝ) := (g.reward (s i) * g.weight i (s i)) *
        (shift ε j + g.load s j + g.weight i j)
      have hl : Continuous lhs := by dsimp [lhs, shift]; fun_prop
      have hr : Continuous rhs := by dsimp [rhs, shift]; fun_prop
      have near : ∀ᶠ ε in 𝓝 (0 : ℝ), rhs ε < lhs ε :=
        hr.continuousAt.eventually_lt hl.continuousAt (by simpa [lhs, rhs, shift] using hlt)
      filter_upwards [near] with ε lt he hEq
      exact not_le_of_gt lt (((g.restrictedNash_iff_cross (shift ε) (fun k => (pos ε he k).le)
        M s).mp hEq).2 i j hj hne)
    · exact Eventually.of_forall fun _ _ he => hs he.1
  have right : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, he, all⟩ :=
    (right.and ((eventually_all.mpr fails).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨s, hs⟩ := positive (shift ε) (pos ε he) g M hm hc
  exact all s he hs

def FourBound (limit : ℕ) : Prop :=
  ∀ bg : Fin 3 → ℝ, (∀ j, 0 < bg j) → ∀ c ∈ fourTemplates,
    (full (rows c)).card ≤ limit → Excludes bg c

theorem four_up_to {limit : ℕ} (certs : FourBound limit)
    (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j) : UpTo 4 bg limit := by
  apply upTo_nonnegative _ bg hb
  intro b hp
  have hnn := fun j => (hp j).le
  have pin : PinBase 4 b := fun g M h a hm => fourPlayersPinned g b hnn M h a hm
  apply by_full_count hnn pin (pairMenus 4 b hnn)
  intro g M hl h
  obtain ⟨q, game, c, obs, he, hc, ha, ord⟩ := sort_obstruction h
  have le : (full (rows c)).card ≤ 4 := by simpa using (full (rows c)).card_le_univ
  rcases four_cover c hc ha obs.someFull le with rfl | mem
  · exact private_case_excluded (fun j => hnn (q j)) obs
  · exact certs _ (fun j => hp (q j)) c mem (he.trans_le hl) game ord obs

theorem bound_one : FourBound 1 := by
  intro bg hb c hc hl
  simp only [fourTemplates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Log.Menu0123.excluded hb
  · exact Log.Menu0113.excluded hb
  all_goals exact absurd hl (by decide)

end Ponds.Menus

namespace Ponds

theorem fourPlayersOneFull (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j) :
    Menus.UpTo 4 bg 1 := Menus.four_up_to Menus.bound_one bg hb

namespace FivePlayers

open Menus

/-- Cases with at least two full menus are the remaining four-player certificates. -/
def FourRemaining : Prop :=
  ∀ bg : Fin 3 → ℝ, (∀ j, 0 < bg j) → ∀ c ∈ fourTemplates,
    2 ≤ (full (rows c)).card → Excludes bg c

theorem five_after_one_full (remaining : FourRemaining) (cases5 : FiveCases)
    (finalCases : ∀ g, FinalObstruction g → False) : FivePlayersThreeResources := by
  apply five_of_finite_exclusions _ cases5 finalCases
  intro bg hb c hc
  rcases le_or_gt (full (rows c)).card 1 with hl | hl
  · exact bound_one bg hb c hc hl
  · exact remaining bg hb c hc hl

end FivePlayers
end Ponds
