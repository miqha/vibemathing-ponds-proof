import FiveFinalTriple
import FivePlayersTransfers

/-! Assumptions of the two one-partner branches and the three ways of
comparing responses. They refer to a single renamed game. Only players in
the same two groups are assumed to be ordered by weight. -/

namespace Ponds.FivePlayers.Final

open Finset Menus

inductive Stage where
  | low
  | opposite
  | change
  | duel
  | solo
  deriving DecidableEq

structure Config where
  stage : Stage
  p : Profile
  q : Profile
  deriving DecidableEq

def Config.zone (c : Config) : Finset Resource :=
  if c.stage = .low then {0, 1} else univ

def Config.returns (c : Config) : Prop := c.stage = .duel ∨ c.stage = .solo
def Config.dual (c : Config) : Prop := c.stage = .opposite ∨ c.stage = .change

instance (c : Config) : Decidable c.returns := by unfold Config.returns; infer_instance
instance (c : Config) : Decidable c.dual := by unfold Config.dual; infer_instance

variable {g : Game 5 3} {p q : Profile} {e : Players} {r : Resources} {c : Config}

theorem order_targets (hr : r 0 = 0) : (r 1 = 1 ∧ r 2 = 2) ∨ (r 1 = 2 ∧ r 2 = 1) := by
  have a := r.injective.ne (by decide : (0 : Resource) ≠ 1)
  have b := r.injective.ne (by decide : (0 : Resource) ≠ 2)
  have d := r.injective.ne (by decide : (1 : Resource) ≠ 2)
  rw [hr] at a b
  have cases : ∀ x y : Resource, 0 ≠ x → 0 ≠ y → x ≠ y →
      (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by decide
  exact cases _ _ a b d

theorem pair_rename (e : Players) (hr : r 0 = 0) (hp : PairShape p) :
    PairShape (Rename.profile e r p) := by
  unfold PairShape
  simp only [count_rename, hr]
  rcases order_targets hr with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
    exact hp
  · rw [h₁, h₂]
    exact ⟨hp.1, hp.2.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩

/-- All estimates used after sorting are transported from the original
weight order. No ordering of the weights across groups is required. -/
structure PairGame (g : Game 5 3) : Prop extends Frame g where
  pairs : ∀ s, PinnedAnswer g 0 s → PairShape s
  bounds : ∀ s, PinnedAnswer g 0 s → ∀ i, i ≠ 0 → s i = 0 → ∀ j, j ≠ 0 → Improves g s j →
    g.load s j / g.weight 0 j < (g.reward j / g.reward 0) ^ 2 * relativeWeight g i 0 ∧
    relativeWeight g i j < (relativeWeight g i 0) ^ 2
  reverse : ∀ s, PinnedAnswer g 1 s → Improves g s 0 →
    ∀ i, i ≠ 0 → s i = 1 → relativeWeight g i 0 < relativeWeight g i 1

theorem pair_game (h : FinalObstruction g) (pairs : ∀ s, PinnedAnswer g 0 s → PairShape s)
    (he : e 0 = 0) (hr : r 0 = 0) : PairGame (Rename.game e r g) := by
  have answer {s : Profile} (hp : PinnedAnswer (Rename.game e r g) 0 (Rename.profile e r s)) :
      PinnedAnswer g 0 s := by simpa only [hr] using (answer_rename he r 0).mp hp
  refine ⟨frame_rename h he hr, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨t, rfl⟩ := Rename.profile_surjective e r s
    exact fun hp => pair_rename e hr (pairs t (answer hp))
  · intro s
    obtain ⟨t, rfl⟩ := Rename.profile_surjective e r s
    intro hp i hi ha j hj hm
    have old := answer hp
    have ha' : t (e i) = 0 := by
      simpa only [Rename.profile, Equiv.symm_apply_eq, hr] using ha
    have hb := partner_bounds h.ordered old (pairs t old) (he ▸ e.injective.ne hi) ha'
      (hr ▸ r.injective.ne hj) ((improves_rename he r j).mp hm)
    rw [Rename.load]
    simpa only [relativeWeight, Rename.game, he, hr] using And.intro hb.1 hb.2.2
  · intro s
    obtain ⟨t, rfl⟩ := Rename.profile_surjective e r s
    intro hp hb i hi ha
    have old := (answer_rename he r 1).mp hp
    have back : Improves g t 0 := by simpa only [hr] using (improves_rename he r 0).mp hb
    have hb' : t (e i) = r 1 := by
      simpa only [Rename.profile, Equiv.symm_apply_eq] using ha
    have lt := returning_partner h.ordered
      (hr ▸ r.injective.ne (by decide : (1 : Resource) ≠ 0)) old back
      (he ▸ e.injective.ne hi) hb'
    simpa only [relativeWeight, Rename.game, he, hr] using lt

/-- For low and solo there is no distinguished second answer, and q = p.
The low branch with two players on B may use the exclusion of the other
low branch at the same minimum. -/
structure Scene (c : Config) (g : Game 5 3) : Prop extends PairGame g where
  sorted : Sorted g c.p c.q
  main : PinnedAnswer g 0 c.p
  first : c.p 1 = 0
  move : Improves g c.p 1
  large : Large g c.zone
  low : c.stage = .low → 2 * g.reward 2 < g.reward 0
  best : ¬ c.returns → g.deviationPayoff c.p 0 2 ≤ g.deviationPayoff c.p 0 1
  only : c.stage = .opposite → ¬ Improves g c.p 2
  second : c.dual ∨ c.stage = .duel → PinnedAnswer g (c.q 0) c.q
  switch : c.dual → Improves g c.q 2 ∧ ¬ Improves g c.q (if c.q 0 = 0 then 1 else 0)
  minimum : ∀ s, PinnedAnswer g 0 s → ∀ i, i ≠ 0 → s i = 0 →
    g.weight 1 0 ≤ g.weight i 0 ∨ (c.dual ∧ Improves g s 1 ∧ Improves g s 2)
  previous : c.stage = .low → countAt c.p 1 = 2 →
    ∀ s, s 1 = 0 → countAt s 1 = 1 → ¬ PinnedAnswer g 0 s
  common : c.returns ∨ c.stage = .change → ∀ s, PinnedAnswer g 0 s → Improves g s 1
  back : c.returns → ∀ s, PinnedAnswer g 1 s → Improves g s 0
  alone : c.stage = .solo → ∀ s, PinnedAnswer g 1 s →
    (∀ i, i ≠ 0 → s i ≠ 1) ∧ s 1 = 2 ∧ g.load s 0 < g.weight 1 0 ∧
    ∀ i, i ≠ 0 → i ≠ 1 → g.weight i 0 < g.weight 1 0

theorem Scene.occupied (h : Scene c g) (high : c.stage ≠ .low) {j : Resource}
    {s : Profile} (hp : PinnedAnswer g j s) : Occupied univ s := by
  have wide (a b : Resource) : g.reward b < 2 * g.reward a := by
    have top : g.reward b ≤ g.reward 0 := by
      by_cases hb : b = 0
      · rw [hb]
      · exact (h.prize b hb).le
    exact top.trans_lt (h.large a (by simp [Config.zone, high]))
  intro k _
  exact occupied_of_three_unrestricted g s wide 1 2 3 (by decide) (by decide) (by decide)
    (fun i hi => hp.2 i (by rcases hi with rfl | rfl | rfl <;> decide)) k

theorem Scene.minimal (h : Scene c g) {s : Profile} (hp : PinnedAnswer g 0 s)
    {i : Player} (hi : i ≠ 0) (ha : s i = 0) (hne : i ≠ 1) :
    g.weight 1 0 < g.weight i 0 ∨ (c.dual ∧ Improves g s 1 ∧ Improves g s 2) :=
  (h.minimum s hp i hi ha).imp_left fun le =>
    lt_of_le_of_ne le ((h.general.weights 0).ne hne.symm)

end Ponds.FivePlayers.Final
