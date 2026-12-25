import FiveFinalPayoffs

/-! Extra comparisons used in the low-prize branch with two residents
on B. Evaluate a possible action against the opponents of i in s. -/

namespace Ponds.FivePlayers.Final

open Finset FourPlayersLog Certificates.PackedRows.Row
open Menus.FiveLog hiding Player Resource Profile
open private rivals_add rivals_other from FivePlayersRivals
open private log2_lt log2_mul log2_div from FourPlayersManyLog

variable {g : Game 5 3} {s : Profile} {c : Config} {i : Player} {j k : Resource}

def outbidRows (s : Profile) (i : Player) (j : Resource) : List Row :=
  if s i = 0 then [opposite (gain s i j)]
  else [opposite (gain s i j), weight j i - load j (users s j)]

theorem outbid (h : Scene c g) (src : s i = 0 ∨ s i = 1) (hj : j ≠ s i)
    (alone : users s (s i) = {i}) (ne : (users s j).Nonempty) :
    Positive (point g 1) (outbidRows s i j) := by
  have he : g.payoff s i = g.reward (s i) := by
    change g.reward (s i) * g.weight i (s i) / (∑ t ∈ users s (s i), g.weight t (s i)) = _
    rw [alone, sum_singleton, mul_div_cancel_right₀ _ (g.weight_pos i _).ne']
  unfold outbidRows
  split
  · rename_i ha
    have le : g.deviationPayoff s i j ≤ g.payoff s i := by
      rw [he, ha]
      exact (g.deviationPayoff_le_reward s i j).trans (h.prize j (by rwa [← ha])).le
    exact ⟨_, List.mem_singleton_self _, lose g _ h.general hj le⟩
  · rename_i ha
    have hb := src.resolve_left ha
    have high : g.reward 0 / 2 < g.payoff s i := by
      rw [he, hb]
      have hlarge := h.large 1 (by unfold Config.zone; split <;> simp)
      linarith only [hlarge]
    rcases le_or_gt (g.deviationPayoff s i j) (g.payoff s i) with le | lt
    · exact ⟨_, List.mem_cons_self, lose g _ h.general hj le⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        dominates h.toFrame (high.trans lt) ne⟩

private noncomputable def bid (g : Game 5 3) (s : Profile) (i : Player) (j : Resource) :=
  g.reward j * g.weight i j / (rivals g s i j + g.weight i j)

private theorem bid_here (g : Game 5 3) (s : Profile) (i : Player) :
    bid g s i (s i) = g.payoff s i := by rw [bid, rivals_add, Game.payoff]

private theorem bid_there (g : Game 5 3) (hi : j ≠ s i) :
    bid g s i j = g.deviationPayoff s i j := by rw [bid, rivals_other g s hi, Game.deviationPayoff]

private theorem comparison {R r a b U V : ℝ} (hr : 0 < r) (ht : r < R)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < U) (hv : 0 < V)
    (hm : R * a / (U + a) < r * b / (V + b)) : a / U * (R / r) < b / V := by
  rw [div_lt_div_iff₀ (add_pos hu ha) (add_pos hv hb)] at hm
  rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hu hr) hv]
  nlinarith only [hm, mul_pos (sub_pos.mpr ht) (mul_pos ha hb)]

def oddsRow (s : Profile) (i : Player) (k : Resource) : Row :=
  ratio k i (opponents s i k) -
    (ratio 0 i (opponents s i 0) + (prize 0 - prize k))

private theorem odds_positive (h : Frame g) (hk : k ≠ 0)
    (ha : (opponents s i 0).Nonempty) (hb : (opponents s i k).Nonempty)
    (hm : bid g s i 0 < bid g s i k) : 0 < eval (point g 1) (oddsRow s i k) := by
  have pos := div_pos (g.weight_pos i 0) (mass_pos g 0 ha)
  have prizePos := div_pos (g.reward_pos 0) (g.reward_pos k)
  have cmp := comparison (g.reward_pos k) (h.prize k hk)
    (g.weight_pos i 0) (g.weight_pos i k) (mass_pos g 0 ha) (mass_pos g k hb) hm
  have lt := log2_lt (mul_pos pos prizePos) cmp
  rw [log2_mul pos prizePos, log2_div (g.reward_pos 0) (g.reward_pos k)] at lt
  rwa [oddsRow, eval_sub, eval_add, eval_sub, point_ratio g 1 k i hb, point_ratio g 1 0 i ha,
    point_prize, point_prize, sub_pos]

def oddsRows (s : Profile) (i : Player) (j : Resource) : List Row :=
  if s i = 0 then [opposite (gain s i j), oddsRow s i j]
  else [gain s i j, oddsRow s i (s i)]

theorem odds (h : Frame g) (hj : j ≠ s i) (top : s i = 0 ∨ j = 0)
    (here : (opponents s i (s i)).Nonempty) (there : (opponents s i j).Nonempty) :
    Positive (point g 1) (oddsRows s i j) := by
  unfold oddsRows
  split
  · rename_i ha
    rcases le_or_gt (g.deviationPayoff s i j) (g.payoff s i) with le | lt
    · exact ⟨_, List.mem_cons_self, lose g _ h.general hj le⟩
    have cmp : bid g s i 0 < bid g s i j := by rwa [← ha, bid_here, bid_there g hj]
    rw [ha] at here hj
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), odds_positive h hj here there cmp⟩
  · rename_i ha
    obtain rfl := top.resolve_left ha
    rcases lt_or_ge (g.payoff s i) (g.deviationPayoff s i 0) with lt | le
    · exact ⟨_, List.mem_cons_self, win g _ hj lt⟩
    have ne : g.payoff s i ≠ g.deviationPayoff s i 0 := by
      simpa [Game.payoff, Game.deviationPayoff, Game.backgroundPayoff, Game.backgroundDeviationPayoff]
        using h.general.payoffs s i 0 hj
    have cmp : bid g s i 0 < bid g s i (s i) := by
      rw [bid_there g hj, bid_here]
      exact lt_of_le_of_ne le ne.symm
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
      odds_positive h ha there here cmp⟩

end Ponds.FivePlayers.Final
