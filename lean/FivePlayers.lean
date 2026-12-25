import Model
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
Analytic observations and logical assembly from
`experiments/negative1215/all_five.md`. The two restricted-game existence
claims, the exclusion of opposite singleton targets, and the final finite
exclusion are hypotheses of the assembly theorem. Their certificate proofs
are outside this module.
-/

namespace Ponds.FivePlayers

open scoped BigOperators

abbrev Profile := Fin 5 → Fin 3

/-- Player zero is fixed on `a` and all other players are stable. -/
def PinnedAnswer (g : Game 5 3) (a : Fin 3) (s : Profile) : Prop :=
  s 0 = a ∧
    ∀ i, i ≠ 0 → ∀ j, j ≠ s i → g.deviationPayoff s i j ≤ g.payoff s i

/-- The equilibrium condition when only player zero has the menu `{a, b}`. -/
def TwoChoiceNash (g : Game 5 3) (a b : Fin 3) (s : Profile) : Prop :=
  (s 0 = a ∨ s 0 = b) ∧
    (∀ i, i ≠ 0 → ∀ j, j ≠ s i → g.deviationPayoff s i j ≤ g.payoff s i) ∧
    (∀ j, (j = a ∨ j = b) → j ≠ s 0 → g.deviationPayoff s 0 j ≤ g.payoff s 0)

/-- Player zero has a strict incentive to switch to the specified target. -/
def Improves (g : Game 5 3) (s : Profile) (j : Fin 3) : Prop :=
  g.payoff s 0 < g.deviationPayoff s 0 j

/-- Among the two possible targets, `b` is best in this answer. -/
def BestPinnedAnswer (g : Game 5 3) (a b c : Fin 3) (s : Profile) : Prop :=
  PinnedAnswer g a s ∧ Improves g s b ∧
    g.deviationPayoff s 0 c ≤ g.deviationPayoff s 0 b

/-- The load of the other players on `a`. In a one-partner answer this is
the weight of that partner. -/
noncomputable def partnerWeight (g : Game 5 3) (a : Fin 3) (s : Profile) : ℝ :=
  ∑ i : Fin 5, if i ≠ 0 ∧ s i = a then g.weight i a else 0

theorem partnerWeight_eq (g : Game 5 3) (a : Fin 3) (s : Profile)
    (i : Fin 5) (hi : i ≠ 0) (ha : s i = a)
    (hunique : ∀ j, j ≠ 0 → s j = a → j = i) :
    partnerWeight g a s = g.weight i a := by
  unfold partnerWeight
  rw [Finset.sum_eq_single i]
  · simp [hi, ha]
  · intro j _ hji
    have hn : ¬ (j ≠ 0 ∧ s j = a) :=
      fun h => hji (hunique j h.1 h.2)
    simp [hn]
  · simp

/-- If zero is alone on a maximum-reward resource in a pinned answer, the
answer is already a full equilibrium (Step 1). -/
theorem pinned_nash_of_singleton_at_max (g : Game 5 3) (a : Fin 3) (s : Profile)
    (hs : PinnedAnswer g a s) (hmax : ∀ j, g.reward j ≤ g.reward a)
    (halone : ∀ i, i ≠ 0 → s i ≠ a) :
    g.IsNash s := by
  have hfilter : Finset.univ.filter (fun i : Fin 5 => s i = a) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hne
      exact halone i hne hi
    · rintro rfl
      exact hs.1
  have hload : g.load s a = g.weight 0 a := by
    simp [Game.load, hfilter]
  have hpayoff : g.payoff s 0 = g.reward a := by
    rw [Game.payoff, hs.1, hload]
    exact mul_div_cancel_right₀ _ (g.weight_pos 0 a).ne'
  intro i j hj
  by_cases hi : i = 0
  · subst i
    rw [hpayoff]
    exact (g.deviationPayoff_le_reward s 0 j).trans (hmax j)
  · exact hs.2 i hi j hj

/-- Step 1: a profitable target for zero is occupied when zero has a
partner of no greater weight on the pinned resource. -/
theorem improving_target_occupied_of_partner (g : Game 5 3) (a j : Fin 3)
    (s : Profile) (hs : PinnedAnswer g a s) (hja : j ≠ a)
    (hpartner : ∃ i, i ≠ 0 ∧ s i = a ∧ g.weight i a ≤ g.weight 0 a)
    (hmove : Improves g s j) :
    ∃ k, s k = j := by
  obtain ⟨i, hi, hia, hiw⟩ := hpartner
  by_contra hnone
  have hne (k : Fin 5) : s k ≠ j := fun hk => hnone ⟨k, hk⟩
  have hi_le_zero : g.payoff s i ≤ g.payoff s 0 := by
    simp only [Game.payoff, hia, hs.1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hiw (g.reward_pos a).le)
      (g.load_nonneg s a)
  have hstay := hs.2 i hi j (by simpa only [hia] using hja)
  rw [g.deviationPayoff_of_empty s i j hne] at hstay
  change g.payoff s 0 < g.deviationPayoff s 0 j at hmove
  rw [g.deviationPayoff_of_empty s 0 j hne] at hmove
  exact (not_lt_of_ge (hstay.trans hi_le_zero)) hmove

private theorem pair_load_le (g : Game 5 3) (s : Profile) (i h : Fin 5)
    (hih : i ≠ h) (hs : s i = s h) :
    g.weight i (s i) + g.weight h (s i) ≤ g.load s (s i) := by
  have hsubset :
      ({i, h} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun t => s t = s i) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · simp
    · simp [hs]
  have hsum : (∑ t ∈ ({i, h} : Finset (Fin 5)), g.weight t (s i)) ≤
      ∑ t ∈ Finset.univ.filter (fun t => s t = s i), g.weight t (s i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun t _ _ => (g.weight_pos t (s i)).le)
  simpa [Game.load, Finset.sum_insert, hih] using hsum

private theorem payoff_le_half_for_lighter (g : Game 5 3) (s : Profile) (i h : Fin 5)
    (hih : i ≠ h) (hs : s i = s h) (hw : g.weight i (s i) ≤ g.weight h (s i)) :
    g.payoff s i ≤ g.reward (s i) / 2 := by
  have hload := pair_load_le g s i h hih hs
  have hmass : 2 * g.weight i (s i) ≤ g.load s (s i) := by linarith
  unfold Game.payoff
  apply (div_le_iff₀ (g.load_pos_of_choice s i)).2
  calc
    g.reward (s i) * g.weight i (s i) =
        (g.reward (s i) / 2) * (2 * g.weight i (s i)) := by ring
    _ ≤ (g.reward (s i) / 2) * g.load s (s i) :=
      mul_le_mul_of_nonneg_left hmass (div_nonneg (g.reward_pos (s i)).le (by norm_num))

private theorem collision_if_resource_empty (a b c j : Fin 3)
    (ha : a ≠ j) (hb : b ≠ j) (hc : c ≠ j) :
    a = b ∨ a = c ∨ b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp_all

/-- Step 3 applies when at least three players are stable against every
deviation. In the high-reward range no resource can be empty in such a
profile. -/
theorem occupied_of_three_unrestricted (g : Game 5 3) (s : Profile)
    (hwide : ∀ j k, g.reward k < 2 * g.reward j)
    (i₁ i₂ i₃ : Fin 5) (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃)
    (hstable : ∀ i, i = i₁ ∨ i = i₂ ∨ i = i₃ →
      ∀ j, j ≠ s i → g.deviationPayoff s i j ≤ g.payoff s i) :
    ∀ j, ∃ i, s i = j := by
  intro j
  by_contra hnone
  have hne (i : Fin 5) : s i ≠ j := fun hi => hnone ⟨i, hi⟩
  have lighter_cannot_be_stable (i h : Fin 5) (hih : i ≠ h) (hs : s i = s h)
      (hi : i = i₁ ∨ i = i₂ ∨ i = i₃)
      (hw : g.weight i (s i) ≤ g.weight h (s i)) : False := by
    have hstay := hstable i hi j (hne i).symm
    rw [g.deviationPayoff_of_empty s i j hne] at hstay
    have hhalf := payoff_le_half_for_lighter g s i h hih hs hw
    have hstrict := hwide j (s i)
    linarith
  have no_collision (i h : Fin 5) (hih : i ≠ h) (hs : s i = s h)
      (hi : i = i₁ ∨ i = i₂ ∨ i = i₃) (hh : h = i₁ ∨ h = i₂ ∨ h = i₃) : False := by
    rcases le_total (g.weight i (s i)) (g.weight h (s i)) with hw | hw
    · exact lighter_cannot_be_stable i h hih hs hi hw
    · exact lighter_cannot_be_stable h i hih.symm hs.symm hh (by simpa only [← hs] using hw)
  rcases collision_if_resource_empty (s i₁) (s i₂) (s i₃) j (hne i₁) (hne i₂) (hne i₃)
    with h | h | h
  · exact no_collision i₁ i₂ h₁₂ h (Or.inl rfl) (Or.inr (Or.inl rfl))
  · exact no_collision i₁ i₃ h₁₃ h (Or.inl rfl) (Or.inr (Or.inr rfl))
  · exact no_collision i₂ i₃ h₂₃ h (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

private theorem resource_split (a b c j : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    j = a ∨ j = b ∨ j = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp_all

private theorem improves_at_pinned_answer (g : Game 5 3) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (noNash : ¬ g.HasNash)
    (s : Profile) (hs : PinnedAnswer g a s) :
    Improves g s b ∨ Improves g s c := by
  by_contra h
  have hb : ¬ Improves g s b := fun h' => h (Or.inl h')
  have hc : ¬ Improves g s c := fun h' => h (Or.inr h')
  apply noNash
  refine ⟨s, ?_⟩
  intro i j hj
  by_cases hi : i = 0
  · subst i
    rcases resource_split a b c j hab hac hbc with hja | hjb | hjc
    · exact (hj (hja.trans hs.1.symm)).elim
    · subst j
      exact le_of_not_gt hb
    · subst j
      exact le_of_not_gt hc
  · exact hs.2 i hi j hj

/-- The finite-set argument at the end of Step 5, with a choice of labels
making the common target best in some answer as in Step 6. -/
theorem common_best_target (g : Game 5 3) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (noNash : ¬ g.HasNash)
    (hexists : ∃ s, PinnedAnswer g a s)
    (noOpposite : ∀ p q, PinnedAnswer g a p → PinnedAnswer g a q →
      Improves g p b → ¬ Improves g p c →
      Improves g q c → ¬ Improves g q b → False) :
    ((∀ s, PinnedAnswer g a s → Improves g s b) ∧
      ∃ s, BestPinnedAnswer g a b c s) ∨
    ((∀ s, PinnedAnswer g a s → Improves g s c) ∧
      ∃ s, BestPinnedAnswer g a c b s) := by
  classical
  have progress := improves_at_pinned_answer g a b c hab hac hbc noNash
  by_cases hOnlyB : ∃ p, PinnedAnswer g a p ∧ Improves g p b ∧ ¬ Improves g p c
  · obtain ⟨p, hp, hpb, hpc⟩ := hOnlyB
    left
    refine ⟨?_, p, hp, hpb, le_trans (le_of_not_gt hpc) (le_of_lt hpb)⟩
    intro q hq
    by_contra hqb
    exact noOpposite p q hp hq hpb hpc ((progress q hq).resolve_left hqb) hqb
  · by_cases hOnlyC : ∃ q, PinnedAnswer g a q ∧ Improves g q c ∧ ¬ Improves g q b
    · obtain ⟨q, hq, hqc, hqb⟩ := hOnlyC
      right
      refine ⟨?_, q, hq, hqc, le_trans (le_of_not_gt hqb) (le_of_lt hqc)⟩
      intro p hp
      by_contra hpc
      exact noOpposite p q hp hq ((progress p hp).resolve_right hpc) hpc hqc hqb
    · have hAllB : ∀ p, PinnedAnswer g a p → Improves g p b := by
        intro p hp
        by_contra hpb
        exact hOnlyC ⟨p, hp, (progress p hp).resolve_left hpb, hpb⟩
      have hAllC : ∀ p, PinnedAnswer g a p → Improves g p c := by
        intro p hp
        by_contra hpc
        exact hOnlyB ⟨p, hp, (progress p hp).resolve_right hpc, hpc⟩
      obtain ⟨p, hp⟩ := hexists
      rcases le_total (g.deviationPayoff p 0 c) (g.deviationPayoff p 0 b) with h | h
      · exact Or.inl ⟨hAllB, p, hp, hAllB p hp, h⟩
      · exact Or.inr ⟨hAllC, p, hp, hAllC p hp, h⟩

/-- Step 6: choose a best answer among those with minimum partner weight. -/
theorem exists_minimizing_answer (g : Game 5 3) (a b c : Fin 3)
    (hexists : ∃ p, BestPinnedAnswer g a b c p) :
    ∃ p, BestPinnedAnswer g a b c p ∧
      ∀ q, BestPinnedAnswer g a b c q → partnerWeight g a p ≤ partnerWeight g a q := by
  classical
  let answers : Finset Profile := Finset.univ.filter (BestPinnedAnswer g a b c)
  obtain ⟨p, hp⟩ := hexists
  have hnonempty : answers.Nonempty := ⟨p, by simpa [answers] using hp⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image answers (partnerWeight g a) hnonempty
  refine ⟨q, by simpa [answers] using hq, ?_⟩
  intro t ht
  exact hmin t (by simpa [answers] using ht)

/-- Step 6: the restricted equilibrium has zero on the common target;
the omitted resource is its only possible profitable deviation. -/
theorem restricted_answer_at_target (g : Game 5 3) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (noNash : ¬ g.HasNash)
    (common : ∀ s, PinnedAnswer g a s → Improves g s b)
    (q : Profile) (hq : TwoChoiceNash g a b q) :
    q 0 = b ∧ Improves g q c := by
  obtain ⟨hq0, hothers, hzero⟩ := hq
  have hqb : q 0 = b := by
    rcases hq0 with hqa | hqb
    · have hmove := common q ⟨hqa, hothers⟩
      have hne : b ≠ q 0 := by
        rw [hqa]
        exact hab.symm
      exact (not_lt_of_ge (hzero b (Or.inr rfl) hne) hmove).elim
    · exact hqb
  refine ⟨hqb, ?_⟩
  by_contra hc
  apply noNash
  refine ⟨q, ?_⟩
  intro i j hj
  by_cases hi : i = 0
  · subst i
    rcases resource_split a b c j hab hac hbc with hja | hjb | hjc
    · exact hzero j (Or.inl hja) hj
    · exact (hj (hjb.trans hqb.symm)).elim
    · subst j
      exact le_of_not_gt hc
  · exact hothers i hi j hj

/-- Conditional assembly of the last steps. The branch certificates must
separately establish `noOpposite` and `finalExclusion` for a putative game
without an equilibrium, and the earlier exclusions must establish existence
of the applicable restricted equilibria. -/
theorem exists_nash_of_last_exclusions (g : Game 5 3) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pinnedExists : ¬ g.HasNash → ∃ s, PinnedAnswer g a s)
    (restrictedExists : ¬ g.HasNash → ∀ x y,
      (x = b ∧ y = c) ∨ (x = c ∧ y = b) → ∃ s, TwoChoiceNash g a x s)
    (noOpposite : ¬ g.HasNash → ∀ p q, PinnedAnswer g a p → PinnedAnswer g a q →
      Improves g p b → ¬ Improves g p c →
      Improves g q c → ¬ Improves g q b → False)
    (finalExclusion : ¬ g.HasNash → ∀ x y,
      (x = b ∧ y = c) ∨ (x = c ∧ y = b) →
      (∀ s, PinnedAnswer g a s → Improves g s x) →
      ∀ p q, BestPinnedAnswer g a x y p →
      (∀ s, BestPinnedAnswer g a x y s → partnerWeight g a p ≤ partnerWeight g a s) →
      TwoChoiceNash g a x q → q 0 = x → Improves g q y → False) :
    g.HasNash := by
  classical
  by_contra hn
  have contradiction_for_targets (x y : Fin 3)
      (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y)
      (horder : (x = b ∧ y = c) ∨ (x = c ∧ y = b))
      (hcommon : ∀ s, PinnedAnswer g a s → Improves g s x)
      (hbest : ∃ s, BestPinnedAnswer g a x y s) : False := by
    obtain ⟨p, hp, hmin⟩ := exists_minimizing_answer g a x y hbest
    obtain ⟨q, hq⟩ := restrictedExists hn x y horder
    obtain ⟨hqx, hqy⟩ := restricted_answer_at_target g a x y hax hay hxy hn hcommon q hq
    exact finalExclusion hn x y horder hcommon p q hp hmin hq hqx hqy
  rcases common_best_target g a b c hab hac hbc hn (pinnedExists hn) (noOpposite hn)
    with ⟨hcommon, hbest⟩ | ⟨hcommon, hbest⟩
  · exact contradiction_for_targets b c hab hac hbc (Or.inl ⟨rfl, rfl⟩) hcommon hbest
  · exact contradiction_for_targets c b hac hab hbc.symm (Or.inr ⟨rfl, rfl⟩) hcommon hbest

end Ponds.FivePlayers
