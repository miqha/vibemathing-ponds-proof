import FiveFinalRows

/-! A full-game witness is available after pinning a player or after
deleting one action from each of two different players. At least three
players retain all three actions. This justifies filtering the profile
list by occupancy on resources with reward above half the maximum. -/

namespace Ponds.FivePlayers.Final

open Finset Menus
open Menus.FiveLog hiding Player Resource Profile
open private loss restored from FiveMenuRestrictions
open private collision_if_resource_empty payoff_le_half_for_lighter from FivePlayers

variable {g : Game 5 3} {s : Profile} {N : Menu 5}

def Large (g : Game 5 3) (Z : Finset Resource) : Prop :=
  ∀ j ∈ Z, g.reward 0 < 2 * g.reward j

def Occupied (Z : Finset Resource) (s : Profile) : Prop :=
  ∀ j ∈ Z, ∃ i, s i = j

instance (Z : Finset Resource) (s : Profile) : Decidable (Occupied Z s) := by
  unfold Occupied
  infer_instance

private theorem three_others : ∀ i k : Player, ∃ a b c : Player,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ i ∧ a ≠ k ∧ b ≠ i ∧ b ≠ k ∧ c ≠ i ∧ c ≠ k := by
  decide +kernel

theorem witness_occupied (h : Frame g) {Z : Finset Resource} (large : Large g Z)
    (w : Witness g 0 allMenus N s) (i k : Player) (free : ∀ t, t ≠ i → t ≠ k → N t = univ) :
    Occupied Z s := by
  intro j hj
  by_contra! empty
  have above (t : Player) (ht : N t = univ) : g.reward (s t) / 2 < g.payoff s t := by
    have le : g.reward (s t) ≤ g.reward 0 := by
      by_cases he : s t = 0
      · rw [he]
      · exact (h.prize _ he).le
    have less : g.deviationPayoff s t j < g.payoff s t := by
      simpa [Game.backgroundPayoff, Game.backgroundDeviationPayoff, Game.payoff,
        Game.deviationPayoff] using w.stay t j (by rw [ht]; exact mem_univ _) (empty t).symm
    rw [g.deviationPayoff_of_empty s t j empty] at less
    linarith only [large j hj, le, less]
  have distinct (a b : Player) (hab : a ≠ b) (ha : N a = univ) (hb : N b = univ) :
      s a ≠ s b := by
    intro he
    rcases le_total (g.weight a (s a)) (g.weight b (s a)) with le | le
    · exact not_le_of_gt (above a ha) (payoff_le_half_for_lighter g s a b hab he le)
    · exact not_le_of_gt (above b hb)
        (payoff_le_half_for_lighter g s b a hab.symm he.symm (by rwa [← he]))
  obtain ⟨a, b, c, ab, ac, bc, ai, ak, bi, bk, ci, ck⟩ := three_others i k
  have ha := free a ai ak
  have hb := free b bi bk
  have hc := free c ci ck
  exact (collision_if_resource_empty _ _ _ _ (empty a) (empty b) (empty c)).elim
    (distinct a b ab ha hb) (fun d => d.elim (distinct a c ac ha hc) (distinct b c bc hb hc))

def admissible : Restriction → Prop
  | .pin _ _ => True
  | .double i _ k _ => i ≠ k
  | .remove _ _ => False

instance (r : Restriction) : Decidable (admissible r) := by
  cases r <;> unfold admissible <;> infer_instance

theorem witness_exists (h : Frame g) {Z : Finset Resource} (large : Large g Z)
    (r : Restriction) (hr : admissible r) :
    ∃ s, Witness g 0 allMenus (r.small allMenus) s ∧ Occupied Z s := by
  cases r with
  | pin i j =>
    obtain ⟨s, w⟩ := h.pin i j (mem_univ _)
    exact ⟨s, w, witness_occupied h large w i i
      (fun t hi _ => by rw [Function.update_of_ne hi])⟩
  | double i a k b =>
    obtain ⟨s, w⟩ := h.two i (mem_full.mpr rfl) k (mem_full.mpr rfl) hr a b
    exact ⟨s, w, witness_occupied h large w i k (fun t hi hk => by
      simp only [cut, Function.update_of_ne hk, Function.update_of_ne hi])⟩
  | remove => exact False.elim hr

def selected (Z : Finset Resource) (N : Menu 5) : List Profile :=
  (profiles N).filter fun s => decide (Occupied Z s)

theorem mem_selected {Z : Finset Resource} (w : Witness g 0 allMenus N s)
    (occ : Occupied Z s) : s ∈ selected Z N :=
  List.mem_filter.mpr ⟨profiles_complete w.allowed, decide_eq_true occ⟩

def alternatives (Z : Finset Resource) (r : Restriction) : List (List (List Row)) :=
  (selected Z (r.small allMenus)).map (branch allMenus (r.small allMenus))

theorem witness_feasible (h : Frame g) (u : ℝ) {Z : Finset Resource} (large : Large g Z)
    (r : Restriction) (hr : admissible r) : Feasible (point g u) (alternatives Z r) := by
  obtain ⟨s, w, occ⟩ := witness_exists h large r hr
  refine ⟨_, List.mem_map.mpr ⟨s, mem_selected w occ, rfl⟩, ?_⟩
  intro rs hrs
  rcases List.mem_append.mp hrs with stay | win
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp stay
    obtain ⟨hj, hne⟩ := mem_deviations.mp hij
    have hl := gain_negative g hne (w.stay i j hj hne)
    exact ⟨_, List.mem_singleton_self _, by simpa [loss, opposite] using hl⟩
  · obtain rfl := List.mem_singleton.mp win
    obtain ⟨i, j, hj, hout, hgain⟩ := w.improve
    have hne : j ≠ s i := fun he => hout (he.symm ▸ w.allowed i)
    exact ⟨gain s i j, List.mem_map.mpr ⟨(i, j), List.mem_filter.mpr
      ⟨mem_deviations.mpr ⟨hj, hne⟩, decide_eq_true hout⟩, rfl⟩, by
        rw [point_gain]; exact gain_positive g hne hgain⟩

end Ponds.FivePlayers.Final
