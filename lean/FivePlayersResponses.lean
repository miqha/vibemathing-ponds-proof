import FivePlayersEmpty
import FivePlayersGeneric

/-!
The case split from experiments/leader1221/five.md. A failure produces
a missing pinned response, the triple on the best resource, the low-prize
case, or one of the three configurations of two responses.
-/

namespace Ponds.FivePlayers

open Finset

def countAt (s : Profile) (j : Fin 3) : ℕ := (univ.filter fun i => s i = j).card

def OrderedFailure (g : Game 5 3) : Prop :=
  ¬ g.HasNash ∧ StrictAnti g.reward ∧ StrictAnti (fun i => g.weight i 0) ∧
    ∀ j, Function.Injective (fun i => g.weight i j)

theorem ordered_failure (hn : ¬ FivePlayersThreeResources) : ∃ g, OrderedFailure g := by
  unfold FivePlayersThreeResources at hn
  obtain ⟨g, hg⟩ := not_forall.mp hn
  have hf : ¬ g.HasRestrictedNash (fun _ => 0) (fun _ => univ) :=
    fun ⟨s, hs⟩ => hg ⟨s, (g.restrictedNash_zero_fullMenu s).mp hs⟩
  obtain ⟨game, _, hno, hr, hw, hd⟩ :=
    g.exists_ordered_background_failure _ (fun _ => le_rfl) hf
  exact ⟨game, (fun ⟨s, hs⟩ => hno ⟨s, (game.restrictedNash_zero_fullMenu s).mpr hs⟩),
    hr, hw, hd⟩

def Responses (g : Game 5 3) : Prop := ∀ j, ∃ p, PinnedAnswer g j p

def PairShape (p : Profile) : Prop :=
  countAt p 0 = 2 ∧ ((countAt p 1 = 2 ∧ countAt p 2 = 1) ∨
    (countAt p 1 = 1 ∧ countAt p 2 = 2))

def TripleShape (p : Profile) : Prop :=
  countAt p 0 = 3 ∧ countAt p 1 = 1 ∧ countAt p 2 = 1

theorem response_shapes {g : Game 5 3} (h : OrderedFailure g) (hr : Responses g)
    {p : Profile} (hp : PinnedAnswer g 0 p) : TripleShape p ∨ PairShape p := by
  have hmax (j : Fin 3) : g.reward j ≤ g.reward 0 := h.2.1.antitone (Fin.zero_le j)
  have hw (i : Fin 5) : g.weight i 0 ≤ g.weight 0 0 := h.2.2.1.antitone (Fin.zero_le i)
  have occupied := pinned_occupied_at_max g 0 hmax hw hr h.1 hp
  have hpos (j : Fin 3) : 0 < countAt p j := by
    obtain ⟨i, hi⟩ := occupied j
    exact card_pos.mpr ⟨i, by simp [hi]⟩
  have hpair : 2 ≤ countAt p 0 := by
    have hex : ∃ i, i ≠ 0 ∧ p i = 0 := by
      by_contra! hnone
      exact h.1 ⟨p, pinned_nash_of_singleton_at_max g 0 p hp hmax hnone⟩
    obtain ⟨i, hi, hpi⟩ := hex
    have hsub : ({i, 0} : Finset (Fin 5)) ⊆ univ.filter (fun t => p t = 0) := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_filter.mpr ⟨mem_univ _, hpi⟩
      · rw [mem_singleton.mp ht]
        exact mem_filter.mpr ⟨mem_univ _, hp.1⟩
    simpa [countAt, hi] using card_le_card hsub
  have htotal : countAt p 0 + countAt p 1 + countAt p 2 = 5 := by
    have hc := sum_card_fiberwise_eq_card_filter univ univ p
    simpa [countAt, Fin.sum_univ_succ, add_assoc] using hc
  have h1 := hpos 1
  have h2 := hpos 2
  unfold TripleShape PairShape
  omega

theorem above_half {g : Game 5 3} (h : OrderedFailure g)
    {p : Profile} (hp : PinnedAnswer g 0 p) (shape : PairShape p) :
    g.reward 0 / 2 < g.payoff p 0 := by
  let residents := univ.filter fun i => p i = 0
  have hz : (0 : Fin 5) ∈ residents := by simp [residents, hp.1]
  have hc : (residents.erase 0).card = 1 := by
    rw [card_erase_of_mem hz]
    exact congrArg (fun n : ℕ => n - 1) shape.1
  obtain ⟨i, hi⟩ := card_eq_one.mp hc
  have hm : i ∈ residents.erase 0 := by simp [hi]
  have hne := (mem_erase.mp hm).1
  have hlt : g.weight i 0 < g.weight 0 0 := h.2.2.1 (Fin.pos_of_ne_zero hne)
  have hload : g.load p 0 = g.weight 0 0 + g.weight i 0 := by
    change (∑ k ∈ residents, g.weight k 0) = _
    rw [← add_sum_erase _ _ hz, hi, sum_singleton]
  have hpos := g.load_pos_of_choice p 0
  rw [hp.1] at hpos
  rw [Game.payoff, hp.1, lt_div_iff₀ hpos, hload]
  nlinarith only [mul_pos (g.reward_pos 0) (sub_pos.mpr hlt)]

def Minimal (g : Game 5 3) (test : Profile → Prop) (p : Profile) : Prop :=
  test p ∧ ∀ q, test q → partnerWeight g 0 p ≤ partnerWeight g 0 q

private theorem minimize (g : Game 5 3) (test : Profile → Prop) (h : ∃ p, test p) :
    ∃ p, Minimal g test p := by
  classical
  let answers := univ.filter test
  obtain ⟨p, hp⟩ := h
  have hne : answers.Nonempty := ⟨p, by simpa [answers] using hp⟩
  obtain ⟨q, hq, hmin⟩ := exists_min_image answers (partnerWeight g 0) hne
  exact ⟨q, by simpa [answers] using hq, fun r hr => hmin r (by simpa [answers] using hr)⟩

def LowPrize (g : Game 5 3) : Prop :=
  2 * g.reward 2 ≤ g.reward 0 ∧ g.reward 0 < 2 * g.reward 1 ∧
  (∀ p, PinnedAnswer g 0 p → Improves g p 1 ∧ ¬ Improves g p 2) ∧
  ∃ p, Minimal g (PinnedAnswer g 0) p

private theorem low_prize {g : Game 5 3} (h : OrderedFailure g) (hr : Responses g)
    (pairs : ∀ p, PinnedAnswer g 0 p → PairShape p) (hl : 2 * g.reward 2 ≤ g.reward 0) :
    LowPrize g := by
  have hmoves (p : Profile) (hp : PinnedAnswer g 0 p) :
      Improves g p 1 ∧ ¬ Improves g p 2 := by
    have h2 : ¬ Improves g p 2 := by
      have hh := above_half h hp (pairs p hp)
      have hd := g.deviationPayoff_le_reward p 0 2
      unfold Improves
      linarith
    refine ⟨?_, h2⟩
    obtain ⟨i, j, hj, hbetter⟩ := g.noNash_iff_strict_deviations.mp h.1 p
    have hz : i = 0 := by
      by_contra hi
      exact (not_lt_of_ge (hp.2 i hi j hj)) hbetter
    subst i
    rw [hp.1] at hj
    fin_cases j
    · exact (hj rfl).elim
    · exact hbetter
    · exact (h2 hbetter).elim
  obtain ⟨p, hp⟩ := hr 0
  have hh := above_half h hp (pairs p hp)
  have h1 : g.payoff p 0 < g.deviationPayoff p 0 1 := (hmoves p hp).1
  exact ⟨hl, by linarith only [hh, h1, g.deviationPayoff_le_reward p 0 1],
    hmoves, minimize g _ (hr 0)⟩

def Only (g : Game 5 3) (x y : Fin 3) (p : Profile) : Prop :=
  PinnedAnswer g 0 p ∧ Improves g p x ∧ ¬ Improves g p y

def SingleTarget (g : Game 5 3) (p : Profile) : Prop := Only g 1 2 p ∨ Only g 2 1 p

def Opposite (g : Game 5 3) (x y : Fin 3) : Prop :=
  ∃ p q, Minimal g (SingleTarget g) p ∧ Only g x y p ∧ Only g y x q

def ReturnToFirst (g : Game 5 3) (x : Fin 3) : Prop :=
  (∀ p, PinnedAnswer g 0 p → Improves g p x) ∧
  (∀ q, PinnedAnswer g x q → Improves g q 0) ∧
  ∃ p, Minimal g (PinnedAnswer g 0) p

def ChangeTarget (g : Game 5 3) (x y : Fin 3) : Prop :=
  (∀ p, PinnedAnswer g 0 p → Improves g p x) ∧
  (∃ p, Minimal g (BestPinnedAnswer g 0 x y) p) ∧
  ∃ q, PinnedAnswer g x q ∧ TwoChoiceNash g 0 x q ∧ Improves g q y

def TwoResponses (g : Game 5 3) : Prop :=
  ∃ x y, ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) ∧
    (Opposite g x y ∨ ReturnToFirst g x ∨ ChangeTarget g x y)

private theorem two_responses {g : Game 5 3} (h : OrderedFailure g) (hr : Responses g) :
    TwoResponses g := by
  by_cases ho : ∃ p q, Only g 1 2 p ∧ Only g 2 1 q
  · obtain ⟨p, q, hp, hq⟩ := ho
    obtain ⟨r, hrmin⟩ := minimize g (SingleTarget g) ⟨p, Or.inl hp⟩
    rcases hrmin.1 with h1 | h2
    · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨r, q, hrmin, h1, hq⟩⟩
    · exact ⟨2, 1, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨r, p, hrmin, h2, hp⟩⟩
  have splitTarget (x y : Fin 3) (hx : 0 ≠ x) (hy : 0 ≠ y) (hxy : x ≠ y)
      (order : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1))
      (hc : ∀ s, PinnedAnswer g 0 s → Improves g s x)
      (hb : ∃ p, BestPinnedAnswer g 0 x y p) : TwoResponses g := by
    refine ⟨x, y, order, Or.inr ?_⟩
    by_cases hback : ∀ q, PinnedAnswer g x q → Improves g q 0
    · exact Or.inl ⟨hc, hback, minimize g _ (hr 0)⟩
    push_neg at hback
    obtain ⟨q, hq, hn⟩ := hback
    have ht : TwoChoiceNash g 0 x q := by
      refine ⟨Or.inr hq.1, hq.2, ?_⟩
      intro j hj hne
      rcases hj with rfl | rfl
      · exact le_of_not_gt hn
      · exact (hne hq.1.symm).elim
    exact Or.inr ⟨hc, minimize g _ hb, q, hq, ht,
      (restricted_answer_at_target g 0 x y hx hy hxy h.1 hc q ht).2⟩
  have hcommon := common_best_target g 0 1 2 (by decide) (by decide) (by decide) h.1 (hr 0)
    (fun p q hp hq h1 h2 h3 h4 => ho ⟨p, q, ⟨hp, h1, h2⟩, hq, h3, h4⟩)
  rcases hcommon with ⟨hc, hb⟩ | ⟨hc, hb⟩
  · exact splitTarget 1 2 (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) hc hb
  · exact splitTarget 2 1 (by decide) (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) hc hb

/-- After establishing pinned responses, this is the list of remaining
families of exclusions. All conditions concern a single ordered game. -/
def Remaining (g : Game 5 3) : Prop :=
  (∃ p, PinnedAnswer g 0 p ∧ TripleShape p) ∨
  ((∀ p, PinnedAnswer g 0 p → PairShape p) ∧
    (LowPrize g ∨ ((∀ j k, g.reward k < 2 * g.reward j) ∧
      (∀ j q, PinnedAnswer g j q → ∀ k, ∃ i, q i = k) ∧ TwoResponses g)))

theorem remaining_of_failure {g : Game 5 3} (h : OrderedFailure g) (hr : Responses g) :
    Remaining g := by
  by_cases ht : ∃ p, PinnedAnswer g 0 p ∧ TripleShape p
  · exact Or.inl ht
  have pairs (p : Profile) (hp : PinnedAnswer g 0 p) : PairShape p :=
    (response_shapes h hr hp).resolve_left (fun hs => ht ⟨p, hp, hs⟩)
  refine Or.inr ⟨pairs, ?_⟩
  by_cases hl : 2 * g.reward 2 ≤ g.reward 0
  · exact Or.inl (low_prize h hr pairs hl)
  have wide (j k : Fin 3) : g.reward k < 2 * g.reward j := by
    have hu := h.2.1.antitone (Fin.zero_le k)
    have hd := h.2.1.antitone (show j ≤ 2 by omega)
    linarith only [hu, hd, hl]
  refine Or.inr ⟨wide, ?_, two_responses h hr⟩
  intro j q hq
  exact occupied_of_three_unrestricted g q wide 1 2 3 (by decide) (by decide) (by decide)
    (fun i hi => hq.2 i (by rcases hi with rfl | rfl | rfl <;> decide))

/-- The two premises still require the subgame theorem and finite exclusions. -/
theorem five_of_response_exclusions
    (four : ∀ (game : Game 4 3) (bg : Fin 3 → ℝ), (∀ j, 0 ≤ bg j) →
      game.HasRestrictedNash bg (fun _ => univ))
    (exclude : ∀ g, OrderedFailure g → Responses g → Remaining g → False) :
    FivePlayersThreeResources := by
  by_contra hn
  obtain ⟨g, hg⟩ := ordered_failure hn
  have hr : Responses g := exists_pinnedAnswer_of_four_with_backgrounds four g
  exact exclude g hg hr (remaining_of_failure hg hr)

end Ponds.FivePlayers
