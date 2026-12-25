import FiveFinalPairs

/-! Logarithmic consequences of the one-partner estimates. In particular
the load bound with the square of a prize ratio implies the weaker bound
with that ratio to the first power. -/

namespace Ponds.FivePlayers.Final

open Finset FourPlayersLog Certificates.PackedRows.Row
open Menus.FiveLog hiding Player Resource Profile
open private log2_lt log2_mul log2_div log2_two from FourPlayersManyLog

variable {g : Game 5 3} {s : Profile} {c : Config} {i : Player} {j : Resource}

def rel (j : Resource) (i : Player) : Row := weight j i - weight j 0
def total (s : Profile) (j : Resource) : Row := load j (users s j) - weight j 0
def weightBound (i : Player) (j : Resource) : Row := rel 0 i + rel 0 i - rel j i

def loadBound (s : Profile) (i : Player) (j : Resource) (strong : Bool) : Row :=
  let d := prize j - prize 0
  rel 0 i + (if strong then d + d else d) - total s j

def reverseLoad (s : Profile) : Row := total s 1 + (prize 0 - prize 1) - total s 0

def halfGap (j : Resource) : Row := prize j + unitRow - prize 0

theorem point_rel (g : Game 5 3) (j : Resource) (i : Player) :
    eval (point g 1) (rel j i) = log2 (relativeWeight g i j) := by
  rw [rel, eval_sub, point_weight, point_weight, relativeWeight,
    log2_div (g.weight_pos i j) (g.weight_pos 0 j)]

theorem point_total (g : Game 5 3) (ne : (users s j).Nonempty) :
    eval (point g 1) (total s j) = log2 (g.load s j / g.weight 0 j) := by
  have pos : 0 < g.load s j := mass_pos g j ne
  rw [total, eval_sub, point_load g 1 j ne, point_weight,
    log2_div pos (g.weight_pos 0 j)]
  rfl

theorem half_gap (g : Game 5 3) {j : Resource} (h : g.reward 0 < 2 * g.reward j) :
    0 < eval (point g 1) (halfGap j) := by
  have cmp := log2_lt (g.reward_pos 0) h
  rw [log2_mul (by norm_num) (g.reward_pos j), log2_two] at cmp
  simp only [halfGap, eval_sub, eval_add, point_prize, eval_unitRow]
  linarith only [cmp]

theorem low_gap (h : Scene c g) (low : c.stage = .low) :
    0 < eval (point g 1) (opposite (halfGap 2)) := by
  have cmp := log2_lt (mul_pos (by norm_num) (g.reward_pos 2)) (h.low low)
  rw [log2_mul (by norm_num) (g.reward_pos 2), log2_two] at cmp
  simp only [opposite, halfGap, eval_sub, eval_add, point_prize, eval_unitRow]
  linarith only [cmp]

theorem small_a (h : Frame g) :
    0 < eval (point g 1) (unitRow - (load 0 {0, 1} - weight 0 0)) := by
  have ne : ({0, 1} : Finset Player).Nonempty := ⟨0, by simp⟩
  have lt : g.mass 0 {0, 1} < 2 * g.weight 0 0 := by
    simp [Game.mass]
    linarith only [h.weight 1 (by decide)]
  have cmp := log2_lt (mass_pos g 0 ne) lt
  rw [log2_mul (by norm_num) (g.weight_pos 0 0), log2_two] at cmp
  rw [eval_sub, eval_sub, eval_unitRow, point_load g 1 0 ne, point_weight]
  linarith only [cmp]

theorem weight_bound (h : PairGame g) (hp : PinnedAnswer g 0 s)
    (hi : i ≠ 0) (ha : s i = 0) (hj : j ≠ 0) (hm : Improves g s j) :
    0 < eval (point g 1) (weightBound i j) := by
  have pos (k : Resource) : 0 < relativeWeight g i k :=
    div_pos (g.weight_pos i k) (g.weight_pos 0 k)
  have he := log2_lt (pos j) (h.bounds s hp i hi ha j hj hm).2
  rw [sq, log2_mul (pos 0) (pos 0)] at he
  rwa [weightBound, eval_sub, eval_add, point_rel, point_rel, sub_pos]

theorem load_bound (h : PairGame g) (hp : PinnedAnswer g 0 s)
    (hi : i ≠ 0) (ha : s i = 0) (hj : j ≠ 0) (hm : Improves g s j)
    (ne : (users s j).Nonempty) (strong : Bool) :
    0 < eval (point g 1) (loadBound s i j strong) := by
  have pos := div_pos (g.reward_pos j) (g.reward_pos 0)
  have own : 0 < relativeWeight g i 0 := div_pos (g.weight_pos i 0) (g.weight_pos 0 0)
  have loadPos : 0 < g.load s j := mass_pos g j ne
  have lt := log2_lt (div_pos loadPos (g.weight_pos 0 j))
    (h.bounds s hp i hi ha j hj hm).1
  rw [log2_mul (pow_pos pos 2) own, sq, log2_mul pos pos,
    log2_div (g.reward_pos j) (g.reward_pos 0)] at lt
  have less := log2_lt (g.reward_pos j) (h.prize j hj)
  cases strong <;>
    simp only [loadBound, Bool.false_eq_true, if_false, if_true, eval_sub, eval_add,
      point_total g ne, point_rel, point_prize] <;> linarith only [lt, less]

theorem return_weight (h : PairGame g) (hp : PinnedAnswer g 1 s)
    (hm : Improves g s 0) (hi : i ≠ 0) (hb : s i = 1) :
    0 < eval (point g 1) (rel 1 i - rel 0 i) := by
  rw [eval_sub, point_rel, point_rel, sub_pos]
  exact log2_lt (div_pos (g.weight_pos i 0) (g.weight_pos 0 0)) (h.reverse s hp hm i hi hb)

theorem return_load (g : Game 5 3) (hs : s 0 = 1) (hm : Improves g s 0)
    (ne : (users s 0).Nonempty) : 0 < eval (point g 1) (reverseLoad s) := by
  have nb : (users s 1).Nonempty := ⟨0, by simp [users, hs]⟩
  have hb : 0 < g.load s 1 := mass_pos g 1 nb
  have ha : 0 < g.load s 0 := mass_pos g 0 ne
  have cmp := win g 1 (by rw [hs]; decide : (0 : Resource) ≠ s 0) hm
  have dst : 0 ∉ users s 0 := by simp [users, hs]
  rw [gain, hs, eval_sub, eval_sub, eval_sub, eval_add, eval_add, point_prize,
    point_prize, point_weight, point_weight, point_load g 1 0 (insert_nonempty _ _),
    point_load g 1 1 nb, mass_insert g 0 dst] at cmp
  rw [reverseLoad, eval_sub, eval_add, eval_sub, point_total g ne, point_total g nb,
    log2_div ha (g.weight_pos 0 0), log2_div hb (g.weight_pos 0 1), point_prize, point_prize]
  have lt := log2_lt ha (lt_add_of_pos_right _ (g.weight_pos 0 0))
  change 0 < log2 (g.reward 0) + log2 (g.weight 0 0) -
    log2 (g.load s 0 + g.weight 0 0) -
    (log2 (g.reward 1) + log2 (g.weight 0 1) - log2 (g.load s 1)) at cmp
  linarith only [cmp, lt]

/-- The light-target rule applies even in profiles in which other
players want to move. Only the two residents of A are used. -/
theorem first_above_half (h : Frame g) (hs : s 0 = 0) (hc : countAt s 0 = 2) :
    g.reward 0 / 2 < g.payoff s 0 := by
  have hz : 0 ∈ users s 0 := by simp [users, hs]
  have he : ((users s 0).erase 0).card = 1 := by
    rw [card_erase_of_mem hz]
    exact congrArg (fun n : ℕ => n - 1) hc
  obtain ⟨i, hi⟩ := card_eq_one.mp he
  have hne := (mem_erase.mp (show i ∈ (users s 0).erase 0 by simp [hi])).1
  have hload : g.load s 0 = g.weight 0 0 + g.weight i 0 := by
    change (∑ k ∈ users s 0, g.weight k 0) = _
    rw [← add_sum_erase _ _ hz, hi, sum_singleton]
  have pos := g.load_pos_of_choice s 0
  rw [hs] at pos
  rw [Game.payoff, hs, lt_div_iff₀ pos, hload]
  nlinarith only [mul_pos (g.reward_pos 0) (sub_pos.mpr (h.weight i hne))]

theorem dominates (h : Frame g) (high : g.reward 0 / 2 < g.deviationPayoff s i j)
    (ne : (users s j).Nonempty) : 0 < eval (point g 1) (weight j i - load j (users s j)) := by
  have le : g.reward j ≤ g.reward 0 := by
    by_cases hj : j = 0
    · rw [hj]
    · exact (h.prize _ hj).le
  have lt := lt_of_le_of_lt (div_le_div_of_nonneg_right le (by norm_num : (0 : ℝ) ≤ 2)) high
  rw [Game.deviationPayoff, lt_div_iff₀ (g.destination_pos s i j)] at lt
  have small : g.load s j < g.weight i j := by
    apply lt_of_mul_lt_mul_left _ (g.reward_pos j).le
    linarith only [lt]
  rw [eval_sub, point_weight, point_load g 1 _ ne, sub_pos]
  exact log2_lt (mass_pos g _ ne) small

theorem light_target (h : Frame g) (hs : s 0 = 0) (hc : countAt s 0 = 2)
    (hj : j ≠ 0) (ne : (users s j).Nonempty) :
    Positive (point g 1) [opposite (gain s 0 j), weight j 0 - load j (users s j)] := by
  have hn : j ≠ s 0 := by rwa [hs]
  rcases le_or_gt (g.deviationPayoff s 0 j) (g.payoff s 0) with le | lt
  · exact ⟨_, List.mem_cons_self, lose g _ h.general hn le⟩
  · exact ⟨_, by simp, dominates h ((first_above_half h hs hc).trans lt) ne⟩

end Ponds.FivePlayers.Final
