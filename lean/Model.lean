import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! The complete-menu, zero-background model in ../PROBLEM.md. -/

namespace Ponds

open Finset
open scoped BigOperators

structure Game (n m : ℕ) where
  reward : Fin m → ℝ
  weight : Fin n → Fin m → ℝ
  reward_pos : ∀ j, 0 < reward j
  weight_pos : ∀ i j, 0 < weight i j

namespace Game

variable {n m : ℕ} (g : Game n m)

/-- The total weight of the players using resource j. -/
def load (s : Fin n → Fin m) (j : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => s i = j), g.weight i j

noncomputable def payoff (s : Fin n → Fin m) (i : Fin n) : ℝ :=
  g.reward (s i) * g.weight i (s i) / g.load s (s i)

/-- The payoff after i switches to j, used only for j distinct from s i. -/
noncomputable def deviationPayoff (s : Fin n → Fin m) (i : Fin n) (j : Fin m) : ℝ :=
  g.reward j * g.weight i j / (g.load s j + g.weight i j)

/-- Equality of payoffs is permitted in equilibrium. -/
def IsNash (s : Fin n → Fin m) : Prop :=
  ∀ i j, j ≠ s i → g.deviationPayoff s i j ≤ g.payoff s i

def HasNash : Prop := ∃ s, g.IsNash s

theorem load_nonneg (s : Fin n → Fin m) (j : Fin m) : 0 ≤ g.load s j := by
  unfold load
  exact Finset.sum_nonneg fun i _ => (g.weight_pos i j).le

theorem weight_le_load_of_choice (s : Fin n → Fin m) (i : Fin n) :
    g.weight i (s i) ≤ g.load s (s i) := by
  unfold load
  exact Finset.single_le_sum (fun k _ => (g.weight_pos k (s i)).le) (by simp)

theorem load_pos_of_choice (s : Fin n → Fin m) (i : Fin n) :
    0 < g.load s (s i) :=
  (g.weight_pos i (s i)).trans_le (g.weight_le_load_of_choice s i)

theorem destination_pos (s : Fin n → Fin m) (i : Fin n) (j : Fin m) :
    0 < g.load s j + g.weight i j :=
  add_pos_of_nonneg_of_pos (g.load_nonneg s j) (g.weight_pos i j)

theorem load_eq_zero_of_empty (s : Fin n → Fin m) (j : Fin m)
    (h : ∀ i, s i ≠ j) : g.load s j = 0 := by
  simp [load, h]

theorem deviationPayoff_of_empty (s : Fin n → Fin m) (i : Fin n) (j : Fin m)
    (h : ∀ k, s k ≠ j) : g.deviationPayoff s i j = g.reward j := by
  rw [deviationPayoff, g.load_eq_zero_of_empty s j h, zero_add]
  exact mul_div_cancel_right₀ _ (g.weight_pos i j).ne'

/-- Updating the actual profile gives exactly the stated deviation payoff. -/
theorem payoff_update (s : Fin n → Fin m) (i : Fin n) (j : Fin m) (hj : j ≠ s i) :
    g.payoff (Function.update s i j) i = g.deviationPayoff s i j := by
  have hmembers : univ.filter (fun k => Function.update s i j k = j) =
      insert i (univ.filter (fun k => s k = j)) := by
    ext k
    by_cases hk : k = i
    · simp [hk]
    · simp [Function.update_of_ne hk, hk]
  have hout : i ∉ univ.filter (fun k => s k = j) := by simp [hj.symm]
  rw [payoff, Function.update_self, deviationPayoff, load, hmembers, sum_insert hout,
    add_comm, load]

theorem isNash_iff_updates (s : Fin n → Fin m) :
    g.IsNash s ↔ ∀ i j, g.payoff (Function.update s i j) i ≤ g.payoff s i := by
  constructor
  · intro hs i j
    by_cases hj : j = s i
    · simp [hj]
    · rw [g.payoff_update s i j hj]
      exact hs i j hj
  · intro h i j hj
    rw [← g.payoff_update s i j hj]
    exact h i j

theorem deviationPayoff_le_reward (s : Fin n → Fin m) (i : Fin n) (j : Fin m) :
    g.deviationPayoff s i j ≤ g.reward j := by
  apply (div_le_iff₀ (g.destination_pos s i j)).2
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (g.load_nonneg s j))
    (g.reward_pos j).le

theorem isNash_iff_cross (s : Fin n → Fin m) :
    g.IsNash s ↔ ∀ i j, j ≠ s i →
      (g.reward j * g.weight i j) * g.load s (s i) ≤
        (g.reward (s i) * g.weight i (s i)) * (g.load s j + g.weight i j) := by
  unfold IsNash payoff deviationPayoff
  exact forall_congr' fun i => forall_congr' fun j =>
    imp_congr_right fun _ => div_le_div_iff₀ (g.destination_pos s i j) (g.load_pos_of_choice s i)

theorem noNash_iff_strict_deviations :
    ¬g.HasNash ↔ ∀ s, ∃ i j, j ≠ s i ∧ g.payoff s i < g.deviationPayoff s i j := by
  classical
  simp only [HasNash, IsNash, not_exists, not_forall, _root_.not_imp, not_le, exists_prop]

end Game

/-- Four players and exactly three resources. -/
def FourPlayersThreeResources : Prop := ∀ g : Game 4 3, g.HasNash

/-- Five players and exactly three resources. -/
def FivePlayersThreeResources : Prop := ∀ g : Game 5 3, g.HasNash

/-- Four players and any finite number of resources strictly greater than three. -/
def FourPlayersManyResources : Prop := ∀ m : ℕ, 3 < m → ∀ g : Game 4 m, g.HasNash

end Ponds
