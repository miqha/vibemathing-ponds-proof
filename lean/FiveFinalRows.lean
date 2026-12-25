import FiveFinalFrame
import FiveMenuCheck

/-! Common logarithmic comparisons for the final full game. The slot for
the empty coalition on A is free. It carries a positive unit for the
affine terms in the certificates. All actual coalitions are nonempty. -/

namespace Ponds.FivePlayers.Final

open Menus FourPlayersLog Certificates.PackedRows.Row
open Menus.FiveLog hiding Player Resource Profile
open private arrow_sound triangle_sound from FiveMenuShapes
open private log2_lt log2_mul log2_div log2_two from FourPlayersManyLog

noncomputable def point (g : Game 5 3) (u : ℝ) : Point :=
  Function.update (coordinates g) 1 u

def unitRow : Row := .basis 1
def whole (scaled : Bool) : Row :=
  if scaled then (unitRow + unitRow) + (unitRow + unitRow) + unitRow else unitRow
noncomputable def unitValue (scaled : Bool) : ℝ := if scaled then 1 / 5 else 1

variable (g : Game 5 3) (u : ℝ)

@[simp] theorem eval_unitRow : eval (point g u) unitRow = u := by
  simp [unitRow, point]

@[simp] theorem eval_whole (scaled : Bool) :
    eval (point g (unitValue scaled)) (whole scaled) = 1 := by
  cases scaled <;> simp [whole] <;> norm_num [unitValue]

@[simp] theorem point_prize (j : Resource) :
    eval (point g u) (prize j) = log2 (g.reward j) := by
  rw [← eval_prize, prize, eval_basis, eval_basis, point, Function.update_of_ne]
  intro he
  have := congrArg Fin.val he
  change 33 * j.val = 1 at this
  omega

theorem point_load (j : Resource) {S : Finset Player} (hs : S.Nonempty) :
    eval (point g u) (load j S) = log2 (g.mass j S) := by
  have nonzero : (encode S).val ≠ 0 := by
    intro hz
    obtain ⟨i, hi⟩ := hs
    have hm : i ∈ decode (encode S).val := by rwa [decode_encode]
    simp [hz, decode] at hm
  rw [← eval_load, load, eval_basis, eval_basis, point, Function.update_of_ne]
  intro he
  have := congrArg Fin.val he
  change 33 * j.val + 1 + (encode S).val = 1 at this
  omega

@[simp] theorem point_weight (j : Resource) (i : Player) :
    eval (point g u) (weight j i) = log2 (g.weight i j) := by
  rw [weight, point_load g u j (by simp)]
  simp [Game.mass]

@[simp] theorem point_gain (s : Profile) (i : Player) (j : Resource) :
    eval (point g u) (gain s i j) = eval (coordinates g) (gain s i j) := by
  have nonempty : (users s (s i)).Nonempty := ⟨i, by simp [users]⟩
  simp only [gain, eval_add, eval_sub, point_prize, eval_prize, point_weight, eval_weight,
    point_load g u _ nonempty, point_load g u _ (Finset.insert_nonempty _ _), eval_load]

theorem win {s : Profile} {i : Player} {j : Resource} (hne : j ≠ s i)
    (h : g.payoff s i < g.deviationPayoff s i j) :
    0 < eval (point g u) (gain s i j) := by
  rw [point_gain]
  apply gain_positive g hne
  simpa [Game.backgroundPayoff, Game.backgroundDeviationPayoff, Game.payoff,
    Game.deviationPayoff] using h

theorem lose (gp : g.GeneralPosition 0) {s : Profile} {i : Player} {j : Resource}
    (hne : j ≠ s i) (h : g.deviationPayoff s i j ≤ g.payoff s i) :
    0 < eval (point g u) (opposite (gain s i j)) := by
  have le : g.backgroundDeviationPayoff 0 s i j ≤ g.backgroundPayoff 0 s i := by
    simpa [Game.backgroundPayoff, Game.backgroundDeviationPayoff, Game.payoff,
      Game.deviationPayoff] using h
  have lt := lt_of_le_of_ne le (gp.payoffs s i j hne).symm
  simpa [opposite] using gain_negative g hne lt

def ratio (j : Resource) (i : Player) (S : Finset Player) : Row := weight j i - load j S

def shifted (j : Resource) (i : Player) (S : Finset Player) : Row :=
  load j (insert i S) - load j S

theorem point_ratio (j : Resource) (i : Player) {S : Finset Player} (hs : S.Nonempty) :
    eval (point g u) (ratio j i S) = log2 (g.weight i j / g.mass j S) := by
  rw [ratio, eval_sub, point_weight, point_load g u _ hs,
    log2_div (g.weight_pos i j) (mass_pos g j hs)]

theorem point_shifted (j : Resource) {i : Player} {S : Finset Player} (hs : S.Nonempty)
    (hi : i ∉ S) :
    eval (point g u) (shifted j i S) = log2 (1 + g.weight i j / g.mass j S) := by
  have hm := mass_pos g j hs
  rw [shifted, eval_sub, point_load g u _ (Finset.insert_nonempty _ _), point_load g u _ hs,
    mass_insert g j hi, ← log2_div (add_pos hm (g.weight_pos i j)) hm, add_div, div_self hm.ne']

inductive Law where
  | unit
  | topReward (j : Resource)
  | topWeight (i : Player)
  | growth (j : Resource) (S : Finset Player) (i : Player)
  | submodular (j : Resource) (S : Finset Player) (i k : Player)
  | singleton (j : Resource) (S : Finset Player) (i k : Player) (d : Log.Direction)
  | ratio (j k : Resource) (i : Player) (S T : Finset Player) (d : Log.Direction)
  | mean (j : Resource) (i k : Player) (upper : Bool)
  | profile (s : Profile)
  | arrow (s t : Profile) (i : Player) (k : Resource)
  | triangle (s : Profile) (i : Player) (forward : Bool)

def Law.Valid : Law → Prop
  | .unit | .profile _ => True
  | .topReward j => j ≠ 0
  | .topWeight i => i ≠ 0
  | .growth _ S i => S.Nonempty ∧ i ∉ S
  | .submodular _ S i k | .singleton _ S i k _ => S.Nonempty ∧ i ≠ k ∧ i ∉ S ∧ k ∉ S
  | .ratio j k i S T _ => j ≠ k ∧ S.Nonempty ∧ T.Nonempty ∧ i ∉ S ∧ i ∉ T
  | .mean _ i k _ => i ≠ k
  | .arrow s t i k =>
      k ≠ s i ∧ t i = s i ∧ users s (s i) ⊆ users t (s i) ∧ users t k ⊆ users s k
  | .triangle s i _ => s i = 0

instance (a : Law) : Decidable a.Valid := by
  cases a <;> unfold Law.Valid <;> infer_instance

def Law.comparisons (scaled : Bool) : Law → List Row
  | .unit => [unitRow]
  | .topReward j => [prize 0 - prize j]
  | .topWeight i => [weight 0 0 - weight 0 i]
  | .growth j S i => [load j (insert i S) - load j S]
  | .submodular j S i k =>
      [load j (insert i S) + load j (insert k S) - (load j S + load j (insert k (insert i S)))]
  | .singleton j S i k d =>
      differences d (weight j i) (weight j k) (load j (insert i S)) (load j (insert k S))
  | .ratio j k i S T d =>
      differences d (Final.ratio j i S) (Final.ratio k i T) (shifted j i S) (shifted k i T)
  | .mean j i k upper =>
      let sum := load j {i, k}
      if upper then [weight j i + whole scaled - sum, weight j k + whole scaled - sum]
      else [sum + sum - (weight j i + weight j k + (whole scaled + whole scaled))]
  | .profile s => (deviations allMenus s).map fun ij => gain s ij.1 ij.2
  | .arrow s t i k => [opposite (gain s i k), gain t i k]
  | .triangle s i f => triangleRows s i f

theorem law_sound (h : Frame g) (scaled : Bool) (a : Law) (ha : a.Valid) :
    Positive (point g (unitValue scaled)) (a.comparisons scaled) := by
  cases a with
  | unit => cases scaled <;> norm_num [Positive, Law.comparisons, unitValue]
  | topReward j =>
    simpa [Positive, Law.comparisons] using log2_lt (g.reward_pos j) (h.prize j ha)
  | topWeight i =>
    simpa [Positive, Law.comparisons] using log2_lt (g.weight_pos i 0) (h.weight i ha)
  | growth j S i =>
    obtain ⟨hs, hi⟩ := ha
    simpa [Positive, Law.comparisons, point_load g _ j hs,
      point_load g _ j (Finset.insert_nonempty i S), mass_insert g j hi] using
      inclusion_increases_load (mass_pos g j hs) (g.weight_pos i j)
  | submodular j S i k =>
    obtain ⟨hs, hne, hi, hk⟩ := ha
    have hn : k ∉ insert i S := by simp [hne.symm, hk]
    simpa [Positive, Law.comparisons, point_load g _ j hs,
      point_load g _ j (Finset.insert_nonempty _ _), mass_insert g j hn, mass_insert g j hi,
      mass_insert g j hk] using submodular_load (mass_pos g j hs)
        (g.weight_pos i j) (g.weight_pos k j)
  | singleton j S i k d =>
    obtain ⟨hs, hne, hi, hk⟩ := ha
    exact signs d (mass_pos g j hs) (g.weight_pos i j) (g.weight_pos k j)
      ((h.general.weights j).ne hne) (point_weight _ _ _ _) (point_weight _ _ _ _)
      (by rw [point_load g _ _ (Finset.insert_nonempty _ _), mass_insert g j hi])
      (by rw [point_load g _ _ (Finset.insert_nonempty _ _), mass_insert g j hk])
  | ratio j k i S T d =>
    obtain ⟨hj, hs, ht, hi, hi'⟩ := ha
    exact signs d (show (0 : ℝ) < 1 by norm_num)
      (div_pos (g.weight_pos i j) (mass_pos g j hs))
      (div_pos (g.weight_pos i k) (mass_pos g k ht))
      (h.general.ratio_ne hj hi hi' hs ht)
      (point_ratio g _ j i hs) (point_ratio g _ k i ht)
      (point_shifted g _ j hs hi) (point_shifted g _ k ht hi')
  | mean j i k upper =>
    have hn : i ≠ k := ha
    have hm : g.mass j {i, k} = g.weight i j + g.weight k j := by
      simp [Game.mass, Finset.sum_pair hn]
    have hb := pair_bounds (g.weight_pos i j) (g.weight_pos k j) ((h.general.weights j).ne hn)
    cases upper
    · simp [Positive, Law.comparisons, point_load g _ j (Finset.insert_nonempty i {k}), hm]
      linarith only [hb.1]
    · simpa [Positive, Law.comparisons, point_load g _ j (Finset.insert_nonempty i {k}), hm,
        add_comm] using hb.2
  | profile s =>
    obtain ⟨i, j, hn, hm⟩ := g.noNash_iff_strict_deviations.mp h.failure s
    exact ⟨gain s i j, List.mem_map.mpr ⟨(i,j), mem_deviations.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩,
      win g _ hn hm⟩
  | arrow s t i k =>
    obtain ⟨hne, same, more, less⟩ := ha
    simpa [Positive, Law.comparisons, opposite] using arrow_sound g h.general hne same more less
  | triangle s i f =>
    have ht := triangle_sound g h.general f ha
    cases f <;> simpa [Positive, Law.comparisons, triangleRows, opposite] using ht

end Ponds.FivePlayers.Final
