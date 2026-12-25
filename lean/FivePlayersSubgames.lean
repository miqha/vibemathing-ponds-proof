import FivePlayers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
The menu restrictions and background loads used in
`experiments/negative1215/all_five.md`, Section 1 of
`experiments/five1221/five.md`, and their auxiliary existence claims.
-/

namespace Ponds.Game

open scoped BigOperators

variable {n m : ℕ}

noncomputable def backgroundPayoff (g : Game n m) (background : Fin m → ℝ)
    (s : Fin n → Fin m) (i : Fin n) : ℝ :=
  g.reward (s i) * g.weight i (s i) / (background (s i) + g.load s (s i))

noncomputable def backgroundDeviationPayoff (g : Game n m) (background : Fin m → ℝ)
    (s : Fin n → Fin m) (i : Fin n) (j : Fin m) : ℝ :=
  g.reward j * g.weight i j / (background j + g.load s j + g.weight i j)

/-- Every chosen action is allowed and no allowed change strictly improves a payoff. -/
def RestrictedNash (g : Game n m) (background : Fin m → ℝ)
    (menu : Fin n → Finset (Fin m)) (s : Fin n → Fin m) : Prop :=
  (∀ i, s i ∈ menu i) ∧
    ∀ i j, j ∈ menu i → j ≠ s i →
      g.backgroundDeviationPayoff background s i j ≤ g.backgroundPayoff background s i

def HasRestrictedNash (g : Game n m) (background : Fin m → ℝ)
    (menu : Fin n → Finset (Fin m)) : Prop :=
  ∃ s, g.RestrictedNash background menu s

theorem restrictedNash_iff_cross (g : Game n m) (background : Fin m → ℝ)
    (hbackground : ∀ j, 0 ≤ background j) (menu : Fin n → Finset (Fin m))
    (s : Fin n → Fin m) :
    g.RestrictedNash background menu s ↔
      (∀ i, s i ∈ menu i) ∧ ∀ i j, j ∈ menu i → j ≠ s i →
        (g.reward j * g.weight i j) * (background (s i) + g.load s (s i)) ≤
          (g.reward (s i) * g.weight i (s i)) *
            (background j + g.load s j + g.weight i j) := by
  have current_pos (i : Fin n) : 0 < background (s i) + g.load s (s i) :=
    add_pos_of_nonneg_of_pos (hbackground (s i)) (g.load_pos_of_choice s i)
  have destination_pos (i : Fin n) (j : Fin m) :
      0 < background j + g.load s j + g.weight i j :=
    add_pos_of_nonneg_of_pos (add_nonneg (hbackground j) (g.load_nonneg s j))
      (g.weight_pos i j)
  unfold RestrictedNash backgroundPayoff backgroundDeviationPayoff
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
    imp_congr_right fun _ => imp_congr_right fun _ =>
      div_le_div_iff₀ (destination_pos i j) (current_pos i)

@[simp]
theorem restrictedNash_zero_fullMenu (g : Game n m) (s : Fin n → Fin m) :
    g.RestrictedNash (fun _ => 0) (fun _ => Finset.univ) s ↔ g.IsNash s := by
  simp [RestrictedNash, backgroundPayoff, backgroundDeviationPayoff, IsNash, payoff,
    deviationPayoff]

/-- Delete player `h`, keeping the remaining players in their original order. -/
def removePlayer (g : Game (n + 1) m) (h : Fin (n + 1)) : Game n m where
  reward := g.reward
  weight i := g.weight (h.succAbove i)
  reward_pos := g.reward_pos
  weight_pos i := g.weight_pos (h.succAbove i)

/-- Place the weight of the pinned player into the corresponding background load. -/
def pinBackground (g : Game (n + 1) m) (background : Fin m → ℝ)
    (h : Fin (n + 1)) (a : Fin m) (j : Fin m) : ℝ :=
  background j + if a = j then g.weight h j else 0

theorem pinBackground_nonneg (g : Game (n + 1) m) (background : Fin m → ℝ)
    (hbackground : ∀ j, 0 ≤ background j) (h : Fin (n + 1)) (a j : Fin m) :
    0 ≤ g.pinBackground background h a j := by
  apply add_nonneg (hbackground j)
  split <;> simp [(g.weight_pos h j).le]

theorem load_insertNth (g : Game (n + 1) m) (h : Fin (n + 1)) (a : Fin m)
    (s : Fin n → Fin m) (j : Fin m) :
    g.load (Fin.insertNth h a s) j =
      (if a = j then g.weight h j else 0) + (g.removePlayer h).load s j := by
  simp only [load, Finset.sum_filter]
  rw [Fin.sum_univ_succAbove _ h]
  simp [removePlayer]

theorem backgroundPayoff_insertNth (g : Game (n + 1) m) (background : Fin m → ℝ)
    (h : Fin (n + 1)) (a : Fin m) (s : Fin n → Fin m) (i : Fin n) :
    g.backgroundPayoff background (Fin.insertNth h a s) (h.succAbove i) =
      (g.removePlayer h).backgroundPayoff (g.pinBackground background h a) s i := by
  simp [backgroundPayoff, load_insertNth, pinBackground, removePlayer, add_assoc]

theorem backgroundDeviationPayoff_insertNth (g : Game (n + 1) m)
    (background : Fin m → ℝ) (h : Fin (n + 1)) (a : Fin m)
    (s : Fin n → Fin m) (i : Fin n) (j : Fin m) :
    g.backgroundDeviationPayoff background (Fin.insertNth h a s) (h.succAbove i) j =
      (g.removePlayer h).backgroundDeviationPayoff
        (g.pinBackground background h a) s i j := by
  simp [backgroundDeviationPayoff, load_insertNth, pinBackground, removePlayer, add_assoc]

/-- Pinning a player preserves every other player's legal actions and comparison of payoffs. -/
theorem restrictedNash_pin_iff (g : Game (n + 1) m) (background : Fin m → ℝ)
    (menu : Fin (n + 1) → Finset (Fin m)) (h : Fin (n + 1)) (a : Fin m)
    (s : Fin n → Fin m) :
    g.RestrictedNash background (Function.update menu h {a}) (Fin.insertNth h a s) ↔
      (g.removePlayer h).RestrictedNash (g.pinBackground background h a)
        (fun i => menu (h.succAbove i)) s := by
  constructor
  · intro ⟨hallowed, hstay⟩
    refine ⟨fun i => ?_, fun i j hj hne => ?_⟩
    · simpa [Function.update_of_ne (Fin.succAbove_ne h i)] using hallowed (h.succAbove i)
    · simpa only [backgroundPayoff_insertNth, backgroundDeviationPayoff_insertNth] using
        hstay (h.succAbove i) j
        (by simpa [Function.update_of_ne (Fin.succAbove_ne h i)] using hj)
        (by simpa using hne)
  · intro ⟨hallowed, hstay⟩
    constructor
    · intro i
      by_cases hi : i = h
      · subst i
        simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa [Function.update_of_ne (Fin.succAbove_ne h k)] using hallowed k
    · intro i j hj hne
      by_cases hi : i = h
      · subst i
        simp at hj hne
        exact (hne hj).elim
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [backgroundPayoff_insertNth, backgroundDeviationPayoff_insertNth]
        exact hstay k j
          (by simpa [Function.update_of_ne (Fin.succAbove_ne h k)] using hj)
          (by simpa using hne)

theorem hasRestrictedNash_pin_iff (g : Game (n + 1) m) (background : Fin m → ℝ)
    (menu : Fin (n + 1) → Finset (Fin m)) (h : Fin (n + 1)) (a : Fin m) :
    g.HasRestrictedNash background (Function.update menu h {a}) ↔
      (g.removePlayer h).HasRestrictedNash (g.pinBackground background h a)
        (fun i => menu (h.succAbove i)) := by
  constructor
  · rintro ⟨s, hs⟩
    have hsh : s h = a := by simpa using hs.1 h
    let rest : Fin n → Fin m := fun i => s (h.succAbove i)
    have hprofile : Fin.insertNth h a rest = s := by
      funext i
      by_cases hi : i = h
      · subst i
        simp [hsh]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [rest]
    refine ⟨rest, (g.restrictedNash_pin_iff background menu h a rest).mp ?_⟩
    rwa [hprofile]
  · rintro ⟨s, hs⟩
    exact ⟨Fin.insertNth h a s, (g.restrictedNash_pin_iff background menu h a s).mpr hs⟩

/-- If an equilibrium disappears upon enlarging menus, a newly allowed action is profitable. -/
theorem exists_improving_restored_action (g : Game n m) (background : Fin m → ℝ)
    (small large : Fin n → Finset (Fin m)) (hsub : ∀ i, small i ⊆ large i)
    (s : Fin n → Fin m) (hs : g.RestrictedNash background small s)
    (hno : ¬ g.HasRestrictedNash background large) :
    ∃ i j, j ∈ large i ∧ j ∉ small i ∧
      g.backgroundPayoff background s i < g.backgroundDeviationPayoff background s i j := by
  by_contra! h
  apply hno
  refine ⟨s, fun i => hsub i (hs.1 i), fun i j hj hne => ?_⟩
  by_cases hjSmall : j ∈ small i
  · exact hs.2 i j hjSmall hne
  · exact h i j hj hjSmall

/-- Deleting a single action gives a witness that this particular action is profitable in the
original game, provided there is no equilibrium of the original game. -/
theorem improves_deleted_action (g : Game n m) (background : Fin m → ℝ)
    (menu : Fin n → Finset (Fin m)) (h : Fin n) (a : Fin m) (s : Fin n → Fin m)
    (hs : g.RestrictedNash background (Function.update menu h ((menu h).erase a)) s)
    (hno : ¬ g.HasRestrictedNash background menu) :
    s h ≠ a ∧ a ∈ menu h ∧
      g.backgroundPayoff background s h < g.backgroundDeviationPayoff background s h a := by
  have hsub (i : Fin n) : Function.update menu h ((menu h).erase a) i ⊆ menu i := by
    by_cases hi : i = h
    · subst i
      simpa only [Function.update_self] using Finset.erase_subset a (menu h)
    · simp [Function.update_of_ne hi]
  obtain ⟨i, j, hj, hjNew, hgain⟩ :=
    g.exists_improving_restored_action background _ _ hsub s hs hno
  have hih : i = h := by
    by_contra hne
    exact hjNew (by simpa [Function.update_of_ne hne] using hj)
  subst i
  have hja : j = a := by
    by_contra hne
    exact hjNew (by simp [Finset.mem_erase, hne, hj])
  subst j
  have hmem : s h ∈ (menu h).erase a := by simpa using hs.1 h
  exact ⟨(Finset.mem_erase.mp hmem).1, hj, hgain⟩

end Ponds.Game

namespace Ponds.FivePlayers

theorem pinnedAnswer_iff_restrictedNash (g : Game 5 3) (a : Fin 3) (s : Profile) :
    PinnedAnswer g a s ↔
      g.RestrictedNash (fun _ => 0)
        (Function.update (fun _ => Finset.univ) 0 {a}) s := by
  have hupdate (i : Fin 5) (hi : i ≠ 0) (j : Fin 3) :
      j ∈ Function.update (fun _ => Finset.univ) 0 {a} i := by
    simp [Function.update_of_ne hi]
  constructor
  · intro ⟨hzero, hstable⟩
    constructor
    · intro i
      by_cases hi : i = 0
      · subst i
        simpa using hzero
      · exact hupdate i hi (s i)
    · intro i j hj hne
      by_cases hi : i = 0
      · subst i
        simp at hj
        exact (hne (hj.trans hzero.symm)).elim
      · simpa [Game.backgroundPayoff, Game.backgroundDeviationPayoff, Game.payoff,
          Game.deviationPayoff] using hstable i hi j hne
  · intro ⟨hallowed, hstay⟩
    refine ⟨by simpa using hallowed 0, fun i hi j hne => ?_⟩
    simpa [Game.backgroundPayoff, Game.backgroundDeviationPayoff, Game.payoff,
      Game.deviationPayoff] using hstay i j (hupdate i hi j) hne

/-- This is the pinning guarantee for five players, conditional on the existence theorem for
four players and nonnegative backgrounds. -/
theorem exists_pinnedAnswer_of_four_with_backgrounds
    (hfour : ∀ (g : Game 4 3) (background : Fin 3 → ℝ), (∀ j, 0 ≤ background j) →
      g.HasRestrictedNash background (fun _ => Finset.univ))
    (g : Game 5 3) (a : Fin 3) : ∃ s, PinnedAnswer g a s := by
  have hback : ∀ j, 0 ≤ g.pinBackground (fun _ => 0) 0 a j :=
    fun j => g.pinBackground_nonneg _ (by simp) 0 a j
  obtain ⟨s, hs⟩ := (g.hasRestrictedNash_pin_iff (fun _ => 0) (fun _ => Finset.univ) 0 a).mpr
    (hfour (g.removePlayer 0) (g.pinBackground (fun _ => 0) 0 a) hback)
  exact ⟨s, (pinnedAnswer_iff_restrictedNash g a s).mpr hs⟩

end Ponds.FivePlayers
