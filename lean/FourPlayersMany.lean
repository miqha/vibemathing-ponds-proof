import Model
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-! The reduction to a square game in `experiments/reduce_n1221/four.md`.
This module leaves the four-by-four unsatisfiability certificate as a separate obligation. -/

namespace Ponds

open scoped BigOperators

private theorem exists_top_embedding {n m : ℕ} (hm : n ≤ m) (r : Fin m → ℝ) :
    ∃ e : Fin n ↪ Fin m, ∀ k, (¬ ∃ j, e j = k) → ∀ j, r k ≤ r (e j) := by
  classical
  let choices := (Finset.univ : Finset (Fin m)).powersetCard n
  have hnonempty : choices.Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    simpa using hm
  obtain ⟨selected, hselected, hmax⟩ :=
    Finset.exists_max_image choices (fun selected => ∑ j ∈ selected, r j) hnonempty
  have hcard : selected.card = n := (Finset.mem_powersetCard.mp hselected).2
  have htop : ∀ a ∈ selected, ∀ b, b ∉ selected → r b ≤ r a := by
    intro a ha b hb
    have hb' : b ∉ selected.erase a := fun h => hb (Finset.mem_of_mem_erase h)
    have hpos : 0 < n := by
      rw [← hcard]
      exact Finset.card_pos.mpr ⟨a, ha⟩
    have hexchange : insert b (selected.erase a) ∈ choices := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_not_mem hb', Finset.card_erase_of_mem ha, hcard]
      omega
    have hle := hmax (insert b (selected.erase a)) hexchange
    change (∑ j ∈ insert b (selected.erase a), r j) ≤ (∑ j ∈ selected, r j) at hle
    rw [Finset.sum_insert hb'] at hle
    linarith [Finset.sum_erase_add selected r ha]
  let toSelected : Fin n ≃ ↥selected := (Finset.equivFinOfCardEq hcard).symm
  let e : Fin n ↪ Fin m :=
    ⟨fun j => (toSelected j).val, fun _ _ h => toSelected.injective (Subtype.ext h)⟩
  refine ⟨e, ?_⟩
  intro k hk j
  have hnotmem : k ∉ selected := by
    intro hmem
    obtain ⟨i, hi⟩ := toSelected.surjective (⟨k, hmem⟩ : ↥selected)
    exact hk ⟨i, congrArg (fun x : ↥selected => x.val) hi⟩
  exact htop (e j) (toSelected j).property k hnotmem

private def restrictResources {n m k : ℕ} (g : Game n m) (e : Fin k ↪ Fin m) : Game n k where
  reward j := g.reward (e j)
  weight i j := g.weight i (e j)
  reward_pos j := g.reward_pos (e j)
  weight_pos i j := g.weight_pos i (e j)

private theorem restrict_load {n m k : ℕ}
    (g : Game n m) (e : Fin k ↪ Fin m) (s : Fin n → Fin k) (j : Fin k) :
    (restrictResources g e).load s j = g.load (fun i => e (s i)) (e j) := by
  simp [Game.load, restrictResources, e.injective.eq_iff]

private theorem restrict_payoff {n m k : ℕ}
    (g : Game n m) (e : Fin k ↪ Fin m) (s : Fin n → Fin k) (i : Fin n) :
    (restrictResources g e).payoff s i = g.payoff (fun a => e (s a)) i := by
  unfold Game.payoff
  rw [restrict_load]
  rfl

private theorem restrict_deviationPayoff {n m k : ℕ} (g : Game n m)
    (e : Fin k ↪ Fin m) (s : Fin n → Fin k) (i : Fin n) (j : Fin k) :
    (restrictResources g e).deviationPayoff s i j =
      g.deviationPayoff (fun a => e (s a)) i (e j) := by
  unfold Game.deviationPayoff
  rw [restrict_load]
  rfl

theorem payoff_of_only_user {n m : ℕ} (g : Game n m)
    (s : Fin n → Fin m) (i : Fin n) (honly : ∀ a, s a = s i → a = i) :
    g.payoff s i = g.reward (s i) := by
  have hfilter : Finset.univ.filter (fun h => s h = s i) = {i} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨honly h, congrArg s⟩
  rw [Game.payoff]
  have hload : g.load s (s i) = g.weight i (s i) := by
    simp [Game.load, hfilter]
  rw [hload]
  exact mul_div_cancel_right₀ _ (g.weight_pos i (s i)).ne'

theorem profitable_to_better_empty {n m : ℕ} (g : Game n m)
    (s : Fin n → Fin m) (i : Fin n) (j : Fin m) (hfree : ∀ a, s a ≠ j)
    (hbetter : g.reward (s i) < g.reward j) : g.payoff s i < g.deviationPayoff s i j := by
  have hbound : g.payoff s i ≤ g.reward (s i) := by
    unfold Game.payoff
    apply (div_le_iff₀ (g.load_pos_of_choice s i)).2
    exact mul_le_mul_of_nonneg_left (g.weight_le_load_of_choice s i) (g.reward_pos (s i)).le
  rw [g.deviationPayoff_of_empty s i j hfree]
  exact hbound.trans_lt hbetter

theorem singleton_cannot_improve_at_lower_reward {n m : ℕ} (g : Game n m)
    (s : Fin n → Fin m) (i : Fin n) (j : Fin m) (honly : ∀ a, s a = s i → a = i)
    (hlower : g.reward j ≤ g.reward (s i)) : g.deviationPayoff s i j ≤ g.payoff s i := by
  rw [payoff_of_only_user g s i honly]
  exact (g.deviationPayoff_le_reward s i j).trans hlower

theorem compare_empty_deviations {n m : ℕ} (g : Game n m)
    (s : Fin n → Fin m) (i : Fin n) (j k : Fin m)
    (hj : ∀ a, s a ≠ j) (hk : ∀ a, s a ≠ k) (hbetter : g.reward j ≤ g.reward k) :
    g.deviationPayoff s i j ≤ g.deviationPayoff s i k := by
  rw [g.deviationPayoff_of_empty s i j hj, g.deviationPayoff_of_empty s i k hk]
  exact hbetter

/-- Restrict to the `n` largest rewards, and lift a Nash profile from that square game. -/
theorem hasNash_of_square {n m : ℕ} (hm : n ≤ m) (g : Game n m)
    (square : ∀ g' : Game n n, g'.HasNash) : g.HasNash := by
  classical
  obtain ⟨e, htop⟩ := exists_top_embedding hm g.reward
  let restricted := restrictResources g e
  obtain ⟨s, hs⟩ := square restricted
  let lifted : Fin n → Fin m := fun a => e (s a)
  refine ⟨lifted, ?_⟩
  intro i j hdiff
  have hpayoff : restricted.payoff s i = g.payoff lifted i := restrict_payoff g e s i
  by_cases hselected : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := hselected
    have hne : k ≠ s i := fun h => hdiff (congrArg (fun a => e a) h)
    have hdev : restricted.deviationPayoff s i k = g.deviationPayoff lifted i (e k) :=
      restrict_deviationPayoff g e s i k
    rw [← hpayoff, ← hdev]
    exact hs i k hne
  · apply (g.deviationPayoff_le_reward lifted i j).trans
    rw [← hpayoff]
    by_cases hsurj : Function.Surjective s
    · have hinj := Finite.injective_iff_surjective.mpr hsurj
      rw [payoff_of_only_user restricted s i (fun _ h => hinj h)]
      exact htop j hselected (s i)
    · have hnotfull : ∃ k, ∀ a, s a ≠ k := by
        simpa only [Function.Surjective, not_forall, not_exists] using hsurj
      obtain ⟨k, hfree⟩ := hnotfull
      have hreward : restricted.reward k ≤ restricted.payoff s i := by
        rw [← restricted.deviationPayoff_of_empty s i k hfree]
        exact hs i k (hfree i).symm
      exact (htop j hselected k).trans hreward

/-- The square case belongs to the range `m > 3` and implies all other cases in the range. -/
theorem fourPlayersManyResources_iff_square :
    FourPlayersManyResources ↔ ∀ g : Game 4 4, g.HasNash := by
  constructor
  · intro hm
    exact hm 4 (by decide)
  · intro h m hm g
    exact hasNash_of_square (by omega) g h

end Ponds
