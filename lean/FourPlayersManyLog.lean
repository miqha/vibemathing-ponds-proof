import Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Local logarithmic inequalities from `experiments/reduce_n1221/four.md`.
The statements below do not encode or replay the four-by-four certificate. -/

namespace Ponds.FourPlayersLog

open scoped BigOperators

noncomputable abbrev log2 (x : ℝ) : ℝ := Real.logb 2 x

private theorem log2_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y :=
  Real.logb_lt_logb (by norm_num : 1 < (2 : ℝ)) hx hxy

private theorem log2_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y :=
  Real.logb_mul hx.ne' hy.ne'

private theorem log2_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x / y) = log2 x - log2 y :=
  Real.logb_div hx.ne' hy.ne'

private theorem log2_two : log2 2 = 1 := Real.logb_self_eq_one (by norm_num)

/-- Divide rewards by the last reward, and each weight column by its first weight. -/
noncomputable def normalize (g : Game 4 4) : Game 4 4 where
  reward j := g.reward j / g.reward 3
  weight i j := g.weight i j / g.weight 0 j
  reward_pos j := div_pos (g.reward_pos j) (g.reward_pos 3)
  weight_pos i j := div_pos (g.weight_pos i j) (g.weight_pos 0 j)

private theorem normalize_load (g : Game 4 4) (s : Fin 4 → Fin 4) (j : Fin 4) :
    (normalize g).load s j = g.load s j / g.weight 0 j := by
  simp only [Game.load, normalize, div_eq_mul_inv, Finset.sum_mul]

private theorem normalize_payoff (g : Game 4 4) (s : Fin 4 → Fin 4) (i : Fin 4) :
    (normalize g).payoff s i = g.payoff s i / g.reward 3 := by
  unfold Game.payoff
  rw [normalize_load]
  change g.reward (s i) / g.reward 3 * (g.weight i (s i) / g.weight 0 (s i)) /
      (g.load s (s i) / g.weight 0 (s i)) = _
  field_simp [(g.reward_pos 3).ne', (g.weight_pos 0 (s i)).ne', (g.load_pos_of_choice s i).ne']
  ring

private theorem normalize_deviationPayoff (g : Game 4 4) (s : Fin 4 → Fin 4)
    (i j : Fin 4) : (normalize g).deviationPayoff s i j = g.deviationPayoff s i j / g.reward 3 := by
  unfold Game.deviationPayoff
  rw [normalize_load]
  change g.reward j / g.reward 3 * (g.weight i j / g.weight 0 j) /
      (g.load s j / g.weight 0 j + g.weight i j / g.weight 0 j) = _
  rw [← add_div]
  field_simp [(g.reward_pos 3).ne', (g.weight_pos 0 j).ne', (g.destination_pos s i j).ne']
  ring

theorem normalize_isNash_iff (g : Game 4 4) (s : Fin 4 → Fin 4) :
    (normalize g).IsNash s ↔ g.IsNash s := by
  unfold Game.IsNash
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [normalize_deviationPayoff, normalize_payoff]
  exact div_le_div_iff_of_pos_right (g.reward_pos 3)

theorem normalize_last_reward_log (g : Game 4 4) : log2 ((normalize g).reward 3) = 0 := by
  simp [normalize, (g.reward_pos 3).ne', log2]

theorem normalize_first_weight_log (g : Game 4 4) (j : Fin 4) :
    log2 ((normalize g).weight 0 j) = 0 := by
  simp [normalize, (g.weight_pos 0 j).ne', log2]

theorem pair_bounds {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    log2 u + log2 v + 2 < 2 * log2 (u + v) ∧
      (log2 (u + v) < 1 + log2 u ∨ log2 (u + v) < 1 + log2 v) := by
  constructor
  · have hsquare : 0 < (u - v)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hproduct : 4 * u * v < (u + v) * (u + v) := by nlinarith
    have hlog := log2_lt (by positivity : 0 < 4 * u * v) hproduct
    have hfour : log2 4 = 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, log2_mul (by norm_num) (by norm_num), log2_two]
      norm_num
    rw [log2_mul (by positivity : 0 < 4 * u) hv,
      log2_mul (by norm_num : 0 < (4 : ℝ)) hu,
      log2_mul (add_pos hu hv) (add_pos hu hv), hfour] at hlog
    linarith
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      have h := log2_lt (add_pos hu hv) (show u + v < 2 * v by linarith)
      rw [log2_mul (by norm_num) hv, log2_two] at h
      exact h
    · left
      have h := log2_lt (add_pos hu hv) (show u + v < 2 * u by linarith)
      rw [log2_mul (by norm_num) hu, log2_two] at h
      exact h

theorem inclusion_increases_load {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    log2 t < log2 (t + u) :=
  log2_lt ht (lt_add_of_pos_right _ hu)

theorem submodular_load {t u v : ℝ} (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    log2 t + log2 (t + u + v) < log2 (t + u) + log2 (t + v) := by
  have huv := mul_pos hu hv
  have hproduct : t * (t + u + v) < (t + u) * (t + v) := by nlinarith
  have hlog := log2_lt (by positivity : 0 < t * (t + u + v)) hproduct
  rwa [log2_mul ht (by positivity), log2_mul (add_pos ht hu) (add_pos ht hv)] at hlog

private theorem positive_log_difference {t u v : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hvu : v < u) :
    0 < log2 (t + u) - log2 (t + v) ∧
      log2 (t + u) - log2 (t + v) < log2 u - log2 v := by
  constructor
  · exact sub_pos.mpr (log2_lt (add_pos ht hv) (by linarith))
  · have hpositive := mul_pos ht (sub_pos.mpr hvu)
    have hratio : (t + u) / (t + v) < u / v := by
      apply (div_lt_div_iff₀ (add_pos ht hv) hv).2
      nlinarith
    have hlog := log2_lt (div_pos (add_pos ht hu) (add_pos ht hv)) hratio
    rwa [log2_div (add_pos ht hu) (add_pos ht hv), log2_div hu hv] at hlog

/-- The four linear implications comparing a singleton difference to a loaded difference. -/
theorem loaded_difference_implications {t u v : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    let x := log2 u - log2 v
    let z := log2 (t + u) - log2 (t + v)
    (0 < x → 0 < z) ∧ (0 < z → z < x) ∧ (x ≤ 0 → z ≤ 0) ∧ (z ≤ 0 → x ≤ z) := by
  dsimp only
  rcases lt_trichotomy v u with hlt | heq | hgt
  · obtain ⟨hpos, hsmall⟩ := positive_log_difference ht hu hv hlt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst v
    simp
  · obtain ⟨hpos, hsmall⟩ := positive_log_difference ht hv hu hgt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- A profitable move is equivalent to its pointwise logarithmic inequality. -/
theorem strict_deviation_iff_log {n m : ℕ} (g : Game n m) (s : Fin n → Fin m)
    (i : Fin n) (k : Fin m) :
    g.payoff s i < g.deviationPayoff s i k ↔
      0 < log2 (g.reward k) + log2 (g.weight i k) + log2 (g.load s (s i))
        - log2 (g.reward (s i)) - log2 (g.weight i (s i))
        - log2 (g.load s k + g.weight i k) := by
  have hsource : 0 < g.payoff s i :=
    div_pos (mul_pos (g.reward_pos (s i)) (g.weight_pos i (s i))) (g.load_pos_of_choice s i)
  have htarget : 0 < g.deviationPayoff s i k :=
    div_pos (mul_pos (g.reward_pos k) (g.weight_pos i k)) (g.destination_pos s i k)
  rw [← Real.logb_lt_logb_iff (by norm_num : 1 < (2 : ℝ)) hsource htarget]
  change log2 (g.payoff s i) < log2 (g.deviationPayoff s i k) ↔ _
  unfold Game.payoff Game.deviationPayoff
  rw [log2_div (mul_pos (g.reward_pos (s i)) (g.weight_pos i (s i)))
      (g.load_pos_of_choice s i),
    log2_div (mul_pos (g.reward_pos k) (g.weight_pos i k)) (g.destination_pos s i k),
    log2_mul (g.reward_pos (s i)) (g.weight_pos i (s i)),
    log2_mul (g.reward_pos k) (g.weight_pos i k)]
  constructor <;> intro h <;> linarith

/-- A column sum indexed by the players in the given coalition. -/
def coalitionLoad {n m : ℕ} (g : Game n m) (j : Fin m) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, g.weight i j

/-- The proof's variable `Y_j(S)` for a nonempty coalition `S`. -/
noncomputable def coalitionLog {n m : ℕ} (g : Game n m) (j : Fin m)
    (S : Finset (Fin n)) : ℝ := log2 (coalitionLoad g j S)

private theorem coalition_load_pos {n m : ℕ} (g : Game n m) (j : Fin m)
    {S : Finset (Fin n)} (hS : S.Nonempty) : 0 < coalitionLoad g j S := by
  obtain ⟨i, hi⟩ := hS
  exact (g.weight_pos i j).trans_le (Finset.single_le_sum (fun a _ => (g.weight_pos a j).le) hi)

private theorem coalition_load_insert {n m : ℕ} (g : Game n m) (j : Fin m)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    coalitionLoad g j (insert i S) = coalitionLoad g j S + g.weight i j := by
  unfold coalitionLoad
  rw [Finset.sum_insert hi, add_comm]

theorem coalition_log_singleton {n m : ℕ} (g : Game n m) (j : Fin m) (i : Fin n) :
    coalitionLog g j {i} = log2 (g.weight i j) := by
  simp [coalitionLog, coalitionLoad]

theorem coalition_pair_bounds {n m : ℕ} (g : Game n m) (j : Fin m) (i k : Fin n)
    (hik : i ≠ k) (hweight : g.weight i j ≠ g.weight k j) :
    coalitionLog g j {i} + coalitionLog g j {k} + 2 < 2 * coalitionLog g j {i, k} ∧
      (coalitionLog g j {i, k} < 1 + coalitionLog g j {i} ∨
        coalitionLog g j {i, k} < 1 + coalitionLog g j {k}) := by
  have hsum : coalitionLoad g j {i, k} = g.weight i j + g.weight k j := by
    simp [coalitionLoad, Finset.sum_pair hik]
  have hlog : coalitionLog g j {i, k} = log2 (g.weight i j + g.weight k j) := congrArg log2 hsum
  rw [coalition_log_singleton g j i, coalition_log_singleton g j k, hlog]
  exact pair_bounds (g.weight_pos i j) (g.weight_pos k j) hweight

theorem coalition_inclusion_log {n m : ℕ} (g : Game n m) (j : Fin m) (i : Fin n)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hi : i ∉ S) :
    coalitionLog g j S < coalitionLog g j (insert i S) := by
  simpa only [coalitionLog, coalition_load_insert g j S i hi] using
    inclusion_increases_load (coalition_load_pos g j hS) (g.weight_pos i j)

theorem coalition_submodular_log {n m : ℕ} (g : Game n m) (j : Fin m) (i k : Fin n)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hi : i ∉ S) (hk : k ∉ S) (hik : i ≠ k) :
    coalitionLog g j S + coalitionLog g j (insert k (insert i S)) <
      coalitionLog g j (insert i S) + coalitionLog g j (insert k S) := by
  have hki : k ∉ insert i S := by simp [hik.symm, hk]
  simpa only [coalitionLog, coalition_load_insert g j S i hi, coalition_load_insert g j S k hk,
    coalition_load_insert g j (insert i S) k hki] using
    submodular_load (coalition_load_pos g j hS) (g.weight_pos i j) (g.weight_pos k j)

theorem coalition_loaded_difference {n m : ℕ} (g : Game n m) (j : Fin m) (i k : Fin n)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hi : i ∉ S) (hk : k ∉ S) :
    let x := coalitionLog g j {i} - coalitionLog g j {k}
    let z := coalitionLog g j (insert i S) - coalitionLog g j (insert k S)
    (0 < x → 0 < z) ∧ (0 < z → z < x) ∧ (x ≤ 0 → z ≤ 0) ∧ (z ≤ 0 → x ≤ z) := by
  dsimp only
  rw [coalition_log_singleton g j i, coalition_log_singleton g j k]
  simpa only [coalitionLog, coalition_load_insert g j S i hi,
    coalition_load_insert g j S k hk] using
    loaded_difference_implications (coalition_load_pos g j hS) (g.weight_pos i j) (g.weight_pos k j)

def users {n m : ℕ} (s : Fin n → Fin m) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => s i = j)

theorem strict_deviation_iff_coalition_log {n m : ℕ} (g : Game n m) (s : Fin n → Fin m)
    (i : Fin n) (k : Fin m) (hne : k ≠ s i) :
    g.payoff s i < g.deviationPayoff s i k ↔
      0 < log2 (g.reward k) + coalitionLog g k {i} + coalitionLog g (s i) (users s (s i))
        - log2 (g.reward (s i)) - coalitionLog g (s i) {i}
        - coalitionLog g k (insert i (users s k)) := by
  have hi : i ∉ users s k := by simpa [users] using hne.symm
  rw [strict_deviation_iff_log, coalition_log_singleton, coalition_log_singleton]
  simp only [coalitionLog, coalition_load_insert g k (users s k) i hi]
  rfl

end Ponds.FourPlayersLog
