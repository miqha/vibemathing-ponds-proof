import FivePlayersResponses
import Batteries.Tactic.OpenPrivate

/-! Partner bounds and the return to A in experiments/easy5_1221/details.md.
Resource 0 is A. Each column is measured in units of player zero's weight. -/

namespace Ponds.FivePlayers

open Finset
open private scaleColumns scale_payoff scale_deviation from FivePlayersEmpty

noncomputable def relativeWeight (g : Game 5 3) (i : Fin 5) (j : Fin 3) :=
  g.weight i j / g.weight 0 j

theorem pair_load {g : Game 5 3} {p : Profile} (hp : PinnedAnswer g 0 p)
    (shape : PairShape p) {i : Fin 5} (hi : i ≠ 0) (ha : p i = 0) :
    g.load p 0 = g.weight 0 0 + g.weight i 0 := by
  let S := univ.filter fun k => p k = 0
  have hz : (0 : Fin 5) ∈ S := by simp [S, hp.1]
  have hs : (S.erase 0).card = 1 := by
    rw [card_erase_of_mem hz]
    exact congrArg (fun n : ℕ => n - 1) shape.1
  obtain ⟨k, hk⟩ := card_eq_one.mp hs
  have hm : i ∈ S.erase 0 := by simp [S, hi, ha]
  rw [hk, mem_singleton] at hm
  subst k
  change (∑ k ∈ S, g.weight k 0) = _
  rw [← add_sum_erase _ _ hz, hk, sum_singleton]

private theorem estimates {R r a b Y : ℝ} (hR : 0 < R) (hr : 0 < r) (hrR : r < R)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hY : 0 ≤ Y)
    (move : R / (1 + a) < r / (Y + 1))
    (stay : r * b / (Y + b) ≤ R * a / (1 + a)) :
    Y < (r / R) ^ 2 * a ∧ Y < a ∧ b < a ^ 2 := by
  have h₁ := (div_lt_div_iff₀ (add_pos one_pos ha) (add_pos_of_nonneg_of_pos hY one_pos)).mp move
  have h₂ := (div_le_div_iff₀ (add_pos_of_nonneg_of_pos hY hb) (add_pos one_pos ha)).mp stay
  have hratio := (div_lt_one hR).mpr hrR
  have hprod : r / R * a < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left (div_pos hr hR).le hratio ha1.le
  have hmove : 1 + Y < r / R * (1 + a) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hR]
    linarith only [h₁]
  have hy : Y < a := by
    linarith only [hmove, mul_lt_mul_of_pos_right hratio (show 0 < 1 + a by positivity)]
  have hs : Y < (r / R) ^ 2 * a := by
    nlinarith only [hmove, mul_pos (sub_pos.mpr hratio) (sub_pos.mpr hprod)]
  have hcross : b * (1 + Y) < a * (Y + b) := by
    apply lt_of_mul_lt_mul_left _ hR.le
    linarith only [mul_lt_mul_of_pos_right h₁ hb, h₂]
  have hb' : b < a ^ 2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1 + Y - a by linarith only [ha1, hY])
    linarith only [hcross, mul_pos ha (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hy))]
  exact ⟨hs, hy, hb'⟩

private theorem scale_load (g : Game 5 3) (p : Profile) (j : Fin 3) :
    (scaleColumns g).load p j = g.load p j / g.weight 0 j := by
  simp only [Game.load, scaleColumns, div_eq_mul_inv, sum_mul]

/-- If zero can profitably join j, both the normalized load and the
normalized weight at j of the unique partner on A are small. -/
theorem partner_bounds {g : Game 5 3} (h : OrderedFailure g)
    {p : Profile} (hp : PinnedAnswer g 0 p) (shape : PairShape p)
    {i : Fin 5} (hi : i ≠ 0) (ha : p i = 0)
    {j : Fin 3} (hj : j ≠ 0) (move : Improves g p j) :
    g.load p j / g.weight 0 j < (g.reward j / g.reward 0) ^ 2 * relativeWeight g i 0 ∧
    g.load p j / g.weight 0 j < relativeWeight g i 0 ∧
    relativeWeight g i j < (relativeWeight g i 0) ^ 2 := by
  have h₀ (k : Fin 3) : (scaleColumns g).weight 0 k = 1 := div_self (g.weight_pos 0 k).ne'
  have hA : (scaleColumns g).load p 0 = 1 + (scaleColumns g).weight i 0 := by
    rw [scale_load, pair_load hp shape hi ha, add_div, div_self (g.weight_pos 0 0).ne']
    rfl
  have hmove : (scaleColumns g).payoff p 0 < (scaleColumns g).deviationPayoff p 0 j := by
    rw [scale_payoff, scale_deviation g p 0 j (by rwa [hp.1])]
    exact move
  have hstay : (scaleColumns g).deviationPayoff p i j ≤ (scaleColumns g).payoff p i := by
    rw [scale_payoff, scale_deviation g p i j (by rwa [ha])]
    exact hp.2 i hi j (by rwa [ha])
  rw [Game.payoff, hp.1, Game.deviationPayoff, hA, scale_load, h₀ 0, h₀ j, mul_one, mul_one] at hmove
  rw [Game.payoff, ha, Game.deviationPayoff, hA, scale_load] at hstay
  exact estimates (g.reward_pos 0) (g.reward_pos j) (h.2.1 (Fin.pos_of_ne_zero hj))
    ((scaleColumns g).weight_pos i 0) ((div_lt_one (g.weight_pos 0 0)).mpr
      (h.2.2.1 (Fin.pos_of_ne_zero hi))) ((scaleColumns g).weight_pos i j)
    (div_nonneg (g.load_nonneg p j) (g.weight_pos 0 j).le) hmove hstay

private theorem reverse_estimate {R r a b X Z : ℝ} (hr : 0 < r)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hX : 0 ≤ X) (hZ : 0 < Z)
    (move : r / Z < R / (X + 1)) (stay : R * a / (X + a) ≤ r * b / Z) : a < b := by
  have h₁ := (div_lt_div_iff₀ hZ (add_pos_of_nonneg_of_pos hX one_pos)).mp move
  have h₂ := (div_le_div_iff₀ (add_pos_of_nonneg_of_pos hX ha) hZ).mp stay
  have hcross : a * (X + 1) < b * (X + a) := by
    apply lt_of_mul_lt_mul_left _ hr.le
    linarith only [mul_lt_mul_of_pos_right h₁ ha, h₂]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ X + 1 by positivity)
  linarith only [hcross, mul_lt_mul_of_pos_left ha1 hb]

theorem returning_partner {g : Game 5 3} (h : OrderedFailure g)
    {j : Fin 3} (hj : j ≠ 0) {q : Profile} (hq : PinnedAnswer g j q)
    (back : Improves g q 0) {i : Fin 5} (hi : i ≠ 0) (hb : q i = j) :
    relativeWeight g i 0 < relativeWeight g i j := by
  let f := scaleColumns g
  have h₀ (k : Fin 3) : f.weight 0 k = 1 := div_self (g.weight_pos 0 k).ne'
  have hmove : f.payoff q 0 < f.deviationPayoff q 0 0 := by
    dsimp only [f]
    rw [scale_payoff, scale_deviation g q 0 0 (by rw [hq.1]; exact hj.symm)]
    exact back
  have hstay : f.deviationPayoff q i 0 ≤ f.payoff q i := by
    have hne : 0 ≠ q i := by rw [hb]; exact hj.symm
    dsimp only [f]
    rw [scale_payoff, scale_deviation g q i 0 hne]
    exact hq.2 i hi 0 hne
  rw [Game.payoff, hq.1, Game.deviationPayoff, h₀ 0, h₀ j, mul_one, mul_one] at hmove
  rw [Game.payoff, hb, Game.deviationPayoff] at hstay
  have hZ : 0 < f.load q j := by simpa only [hq.1] using f.load_pos_of_choice q 0
  exact reverse_estimate (f.reward_pos j) (f.weight_pos i 0)
    ((div_lt_one (g.weight_pos 0 0)).mpr (h.2.2.1 (Fin.pos_of_ne_zero hi)))
    (f.weight_pos i j) (f.load_nonneg q 0) hZ hmove hstay

/-- An answer on the target with a profitable return cannot retain the
original partner on that target. -/
theorem no_common_partner {g : Game 5 3} (h : OrderedFailure g)
    {p : Profile} (hp : PinnedAnswer g 0 p) (shape : PairShape p)
    {i : Fin 5} (hi : i ≠ 0) (ha : p i = 0)
    {j : Fin 3} (hj : j ≠ 0) (move : Improves g p j)
    {q : Profile} (hq : PinnedAnswer g j q) (back : Improves g q 0) :
    q i ≠ j := by
  intro hb
  have hlt := (partner_bounds h hp shape hi ha hj move).2.2
  have hgt := returning_partner h hj hq back hi hb
  have hpos : 0 < relativeWeight g i 0 := div_pos (g.weight_pos i 0) (g.weight_pos 0 0)
  have hle : relativeWeight g i 0 < 1 :=
    (div_lt_one (g.weight_pos 0 0)).mpr (h.2.2.1 (Fin.pos_of_ne_zero hi))
  nlinarith only [hlt, hgt, mul_lt_mul_of_pos_left hle hpos]

end Ponds.FivePlayers
