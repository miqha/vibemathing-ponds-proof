import FiveFinalCheck

/-! The AAABC branch of the final game. The archived affine comparisons
are scaled by five. One unit in the extra coordinate therefore means 1/5
of a binary logarithm, so that the integer bound 8 represents 8/5. -/

namespace Ponds.FivePlayers.Final

open Menus FourPlayersLog Certificates.PackedRows.Row
open Menus.FiveLog hiding Player Resource Profile
open private log2_lt log2_div log2_two from FourPlayersManyLog

variable {g : Game 5 3}

theorem triple_load (h : Frame g) :
    log2 (g.mass 0 {0, 1, 2}) - log2 (g.weight 0 0) < 8 / 5 := by
  have pos := mass_pos g 0 (show ({0, 1, 2} : Finset Player).Nonempty from ⟨0, by simp⟩)
  have weight := g.weight_pos 0 0
  have small : g.mass 0 {0, 1, 2} / g.weight 0 0 < 3 := by
    apply (div_lt_iff₀ weight).mpr
    simp [Game.mass]
    linarith only [h.weight 1 (by decide), h.weight 2 (by decide)]
  have first := log2_lt (div_pos pos weight) small
  rw [log2_div pos weight] at first
  have last := log2_lt (by norm_num : (0 : ℝ) < 3 ^ 5)
    (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  unfold log2 at last
  rw [Real.logb_pow, Real.logb_pow] at last
  change (5 : ℕ) * log2 3 < (8 : ℕ) * log2 2 at last
  rw [log2_two] at last
  norm_num at last
  linarith only [first, last]

theorem best_gain (h : Frame g) (u : ℝ) {s : Profile} (best : BestPinnedAnswer g 0 1 2 s) :
    0 < eval (point g u) (gain s 0 1 - gain s 0 2) := by
  have h₁ : 1 ≠ s 0 := by rw [best.1.1]; decide
  have h₂ : 2 ≠ s 0 := by rw [best.1.1]; decide
  have lt := lt_of_le_of_ne best.2.2 (h.general.targets_ne h₂ h₁ (by decide))
  have pos : 0 < g.deviationPayoff s 0 2 :=
    div_pos (mul_pos (g.reward_pos 2) (g.weight_pos 0 2)) (g.destination_pos s 0 2)
  rw [eval_sub, point_gain, point_gain, eval_gain g s 0 1 h₁, eval_gain g s 0 2 h₂]
  exact sub_pos.mpr (sub_lt_sub_right (log2_lt pos lt) _)

inductive TripleFact where
  | order
  | bound
  | move
  | stay (i : Player) (j : Resource)
  | best

def tripleExtra : TripleFact → Option Claim
  | .order => some (.simple [weight 0 1 - weight 0 2])
  | .bound => some (.simple [whole true + unitRow + unitRow + unitRow -
      (load 0 {0, 1, 2} - weight 0 0)])
  | .move => some (.simple [gain triple 0 1])
  | .stay i j => if i ≠ 0 ∧ j ≠ triple i then
      some (.simple [opposite (gain triple i j)]) else none
  | .best => some (.simple [gain triple 0 1 - gain triple 0 2])

def tripleRules : Rules TripleFact where
  scaled := true
  occupied := ∅
  extra := tripleExtra

theorem triple_satisfies (t : Triple g) : Satisfies tripleRules g := by
  refine ⟨t.toFrame, by simp [Large, tripleRules], ?_⟩
  intro a c hc
  change tripleExtra a = some c at hc
  change c.TrueAt (point g (unitValue true))
  cases a with
  | order =>
    cases hc
    simpa [Claim.TrueAt, Positive] using log2_lt (g.weight_pos 2 0) t.order
  | bound =>
    cases hc
    have ne : ({0, 1, 2} : Finset Player).Nonempty := ⟨0, by simp⟩
    simp [Claim.TrueAt, Positive, point_load g _ 0 ne]
    norm_num [unitValue]
    linarith only [triple_load t.toFrame]
  | move =>
    cases hc
    exact ⟨_, List.mem_singleton_self _, win g _ (by decide : 1 ≠ triple 0) t.best.2.1⟩
  | stay i j =>
    rw [tripleExtra] at hc
    split at hc
    · rename_i ok
      cases hc
      exact ⟨_, List.mem_singleton_self _, lose g _ t.general ok.2 (t.best.1.2 i ok.1 j ok.2)⟩
    · contradiction
  | best =>
    cases hc
    exact ⟨_, List.mem_singleton_self _, best_gain t.toFrame _ t.best⟩

end Ponds.FivePlayers.Final
