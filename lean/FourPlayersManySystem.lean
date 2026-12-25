import FourPlayersMany
import FourPlayersManyGeneric
import FourPlayersManyLog

/-! The semantic system of strict linear comparisons in
`experiments/reduce_n1221/four.md`. The certificate must prove this system inconsistent. -/

namespace Ponds.FourPlayersSystem

open FourPlayersGeneric FourPlayersLog

structure LinearData where
  p : Fin 4 → ℝ
  Y : Fin 4 → Finset (Fin 4) → ℝ

def occupiedPrefix (s : Fin 4 → Fin 4) : Prop :=
  ∀ j k, j < k → (users s k).Nonempty → (users s j).Nonempty

def admissibleMove (s : Fin 4 → Fin 4) (i k : Fin 4) : Prop :=
  k ≠ s i ∧ ¬(users s (s i) = {i} ∧ s i < k) ∧
    ((users s k).Nonempty ∨ ∀ l, ¬(users s l).Nonempty → k ≤ l)

local instance prefixDecidable (s : Fin 4 → Fin 4) : Decidable (occupiedPrefix s) := by
  unfold occupiedPrefix
  infer_instance

local instance admissibleDecidable (s : Fin 4 → Fin 4) (i k : Fin 4) :
    Decidable (admissibleMove s i k) := by
  unfold admissibleMove
  infer_instance

def relevantProfiles : Finset (Fin 4 → Fin 4) := Finset.univ.filter occupiedPrefix

def admissibleMoves : Finset ((Fin 4 → Fin 4) × Fin 4 × Fin 4) :=
  (relevantProfiles ×ˢ Finset.univ).filter (fun x => admissibleMove x.1 x.2.1 x.2.2)

set_option maxHeartbeats 800000 in
theorem relevantProfiles_card : relevantProfiles.card = 75 := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem admissibleMoves_card : admissibleMoves.card = 536 := by
  decide +kernel

def moveValue (x : LinearData) (s : Fin 4 → Fin 4) (i k : Fin 4) : ℝ :=
  x.p k + x.Y k {i} + x.Y (s i) (users s (s i)) - x.p (s i) - x.Y (s i) {i}
    - x.Y k (insert i (users s k))

/-- Normalized values and the families instantiated by the linear certificate. -/
structure NecessaryClauses (x : LinearData) : Prop where
  rewardZero : x.p 3 = 0
  firstWeightZero : ∀ j, x.Y j {0} = 0
  strictRewards : ∀ a : Fin 3, x.p a.succ < x.p a.castSucc
  strictFirstColumn : ∀ a : Fin 3, x.Y 0 {a.succ} < x.Y 0 {a.castSucc}
  pairs : ∀ j i k, i < k →
    x.Y j {i} + x.Y j {k} + 2 < 2 * x.Y j {i, k} ∧
      (x.Y j {i, k} < 1 + x.Y j {i} ∨ x.Y j {i, k} < 1 + x.Y j {k})
  inclusion : ∀ j i S, S.Nonempty → i ∉ S → x.Y j S < x.Y j (insert i S)
  submodularity : ∀ j i k S, i < k → S.Nonempty → i ∉ S → k ∉ S →
    x.Y j S + x.Y j (insert k (insert i S)) < x.Y j (insert i S) + x.Y j (insert k S)
  differences : ∀ j i k S, i < k → S.Nonempty → i ∉ S → k ∉ S →
    let a := x.Y j {i} - x.Y j {k}
    let b := x.Y j (insert i S) - x.Y j (insert k S)
    (0 < a → 0 < b) ∧ (0 < b → b < a) ∧ (a ≤ 0 → b ≤ 0) ∧ (b ≤ 0 → a ≤ b)
  profiles : ∀ s, occupiedPrefix s → ∃ i k, admissibleMove s i k ∧ 0 < moveValue x s i k

private theorem empty_iff_not_used (s : Fin 4 → Fin 4) (j : Fin 4) :
    ¬(users s j).Nonempty ↔ ∀ i, s i ≠ j := by
  simp [users, Finset.Nonempty]

private theorem no_discarded_singleton_move (g : Game 4 4) (hr : StrictAnti g.reward)
    (s : Fin 4 → Fin 4) (i k : Fin 4) (hmove : g.payoff s i < g.deviationPayoff s i k) :
    ¬(users s (s i) = {i} ∧ s i < k) := by
  rintro ⟨honly, hlt⟩
  have hi : ∀ a, s a = s i → a = i := by
    intro a ha
    have hmem : a ∈ users s (s i) := by simp [users, ha]
    simpa [honly] using hmem
  exact (not_lt_of_ge (singleton_cannot_improve_at_lower_reward g s i k hi (hr hlt).le)) hmove

private theorem profitable_admissible_move (g : Game 4 4) (hg : ¬g.HasNash)
    (hr : StrictAnti g.reward) (s : Fin 4 → Fin 4) :
    ∃ i k, admissibleMove s i k ∧ g.payoff s i < g.deviationPayoff s i k := by
  obtain ⟨i, k, hk, hmove⟩ := g.noNash_iff_strict_deviations.mp hg s
  by_cases hoccupied : (users s k).Nonempty
  · exact ⟨i, k, ⟨hk, no_discarded_singleton_move g hr s i k hmove, Or.inl hoccupied⟩, hmove⟩
  · let emptyResources := Finset.univ.filter (fun j : Fin 4 => ¬(users s j).Nonempty)
    have hmem : k ∈ emptyResources := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoccupied⟩
    have hnonempty : emptyResources.Nonempty := ⟨k, hmem⟩
    let best := emptyResources.min' hnonempty
    have hbestMem : best ∈ emptyResources := Finset.min'_mem _ _
    have hbestEmpty : ¬(users s best).Nonempty := by simpa [emptyResources] using hbestMem
    have hbest : ∀ l, ¬(users s l).Nonempty → best ≤ l := by
      intro l hl
      have hmem' : l ∈ emptyResources := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
      exact Finset.min'_le emptyResources l hmem'
    have hless : g.deviationPayoff s i k ≤ g.deviationPayoff s i best :=
      compare_empty_deviations g s i k best ((empty_iff_not_used s k).mp hoccupied)
        ((empty_iff_not_used s best).mp hbestEmpty) (hr.antitone (hbest k hoccupied))
    have hprofitable := hmove.trans_le hless
    exact ⟨i, best, ⟨((empty_iff_not_used s best).mp hbestEmpty i).symm,
      no_discarded_singleton_move g hr s i best hprofitable, Or.inr hbest⟩, hprofitable⟩

/-- Every four-by-four game without equilibrium gives a real assignment to the semantic system. -/
theorem counterexample_implies_necessary_clauses (g : Game 4 4) (hg : ¬g.HasNash) :
    ∃ x : LinearData, NecessaryClauses x := by
  obtain ⟨original, hno, hweights, hrewards, hfirst⟩ := exists_ordered_distinct_noNash g hg
  let g' := normalize original
  have hno' : ¬g'.HasNash := by
    intro ⟨s, hs⟩
    exact hno ⟨s, (normalize_isNash_iff original s).mp hs⟩
  have hrewards' : StrictAnti g'.reward := by
    intro a b hab
    exact (div_lt_div_iff_of_pos_right (original.reward_pos 3)).2 (hrewards hab)
  have hfirst' : StrictAnti (fun i => g'.weight i 0) := by
    intro a b hab
    exact (div_lt_div_iff_of_pos_right (original.weight_pos 0 0)).2 (hfirst hab)
  have hweights' (j : Fin 4) : Function.Injective (fun i => g'.weight i j) := by
    intro a b h
    apply hweights j
    change original.weight a j / original.weight 0 j = original.weight b j / original.weight 0 j at h
    rwa [div_left_inj' (original.weight_pos 0 j).ne'] at h
  refine ⟨⟨fun j => log2 (g'.reward j), coalitionLog g'⟩, ?_⟩
  constructor
  · exact normalize_last_reward_log original
  · intro j
    change coalitionLog g' j {0} = 0
    rw [coalition_log_singleton]
    exact normalize_first_weight_log original j
  · intro a
    exact Real.logb_lt_logb (by norm_num : 1 < (2 : ℝ)) (g'.reward_pos _)
      (hrewards' (Nat.lt_succ_self a.val))
  · intro a
    change coalitionLog g' 0 {a.succ} < coalitionLog g' 0 {a.castSucc}
    rw [coalition_log_singleton g' 0 a.succ, coalition_log_singleton g' 0 a.castSucc]
    exact Real.logb_lt_logb (by norm_num : 1 < (2 : ℝ)) (g'.weight_pos _ 0)
      (hfirst' (Nat.lt_succ_self a.val))
  · intro j i k hik
    exact coalition_pair_bounds g' j i k hik.ne (fun h => hik.ne (hweights' j h))
  · intro j i S hS hi
    exact coalition_inclusion_log g' j i S hS hi
  · intro j i k S hik hS hi hk
    exact coalition_submodular_log g' j i k S hS hi hk hik.ne
  · intro j i k S _ hS hi hk
    exact coalition_loaded_difference g' j i k S hS hi hk
  · intro s _
    obtain ⟨i, k, ha, hp⟩ := profitable_admissible_move g' hno' hrewards' s
    exact ⟨i, k, ha, (strict_deviation_iff_coalition_log g' s i k ha.1).mp hp⟩

/-- Unsatisfiability of the semantic clauses completes this proof route. -/
theorem fourPlayersMany_of_unsatisfiable (hu : ¬∃ x : LinearData, NecessaryClauses x) :
    FourPlayersManyResources := by
  apply fourPlayersManyResources_iff_square.mpr
  intro g
  by_contra hg
  exact hu (counterexample_implies_necessary_clauses g hg)

end Ponds.FourPlayersSystem
