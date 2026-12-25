import PackedRows
import MenuRows

/-! Logarithmic coordinates for the five-player menus with zero background.
Each column has its prize followed by the 32 coalition slots. The empty
coalition never occurs as a denominator in a valid comparison. -/

namespace Ponds.Menus.FiveLog

open FourPlayersLog Certificates.PackedRows.Row
open Log (Direction)

abbrev Player := Fin 5
abbrev Resource := Fin 3
abbrev Profile := Player → Resource
abbrev Row := Certificates.PackedRows.Row 99
abbrev Point := Fin 99 → ℝ

def encode (S : Finset Player) : Fin 32 :=
  ⟨(if (0 : Player) ∈ S then 1 else 0) + (if (1 : Player) ∈ S then 2 else 0) +
    (if (2 : Player) ∈ S then 4 else 0) + (if (3 : Player) ∈ S then 8 else 0) +
    (if (4 : Player) ∈ S then 16 else 0), by split_ifs <;> decide⟩

def decode (m : ℕ) : Finset Player :=
  Finset.univ.filter fun i => m.testBit i.val

theorem decode_encode : ∀ S : Finset Player, decode (encode S).val = S := by decide +kernel

def prize (j : Resource) : Row := .basis ⟨33 * j.val, by omega⟩
def load (j : Resource) (S : Finset Player) : Row :=
  .basis ⟨33 * j.val + 1 + (encode S).val, by omega⟩
def weight (j : Resource) (i : Player) : Row := load j {i}
def gain (s : Profile) (i : Player) (j : Resource) : Row :=
  prize j + weight j i - load j (insert i (users s j)) -
    (prize (s i) + weight (s i) i - load (s i) (users s (s i)))

def opposite (r : Row) : Row := (.basis 0 : Row) - (.basis 0 : Row) - r

def differences (d : Direction) (u v p q : Row) : List Row :=
  match d with
  | .pos => [v - u, p - q]
  | .neg => [u - v, q - p]
  | .upper => [v - u, (u - v) - (p - q)]
  | .lower => [u - v, (p - q) - (u - v)]

def deviations (M : Menu 5) (s : Profile) : List (Player × Resource) :=
  (List.finRange 5).flatMap fun i =>
    ((List.finRange 3).filter fun j => decide (j ∈ M i ∧ j ≠ s i)).map (i, ·)

@[simp] theorem mem_deviations {M : Menu 5} {s : Profile} {i j} :
    (i, j) ∈ deviations M s ↔ j ∈ M i ∧ j ≠ s i := by
  simp [deviations]

def Positive (x : Point) (rs : List Row) : Prop := ∃ r ∈ rs, 0 < eval x r

variable (g : Game 5 3)

noncomputable def coordinates (a : Fin 99) : ℝ :=
  let j : Resource := ⟨a.val / 33, by omega⟩
  if a.val % 33 = 0 then log2 (g.reward j)
  else log2 (g.mass j (decode (a.val % 33 - 1)))

@[simp] theorem eval_prize (j : Resource) :
    eval (coordinates g) (prize j) = log2 (g.reward j) := by
  rw [prize, eval_basis]
  have hdiv : 33 * j.val / 33 = j.val := by omega
  have hmod : 33 * j.val % 33 = 0 := by omega
  simp [coordinates, hdiv, hmod]

@[simp] theorem eval_load (j : Resource) (S : Finset Player) :
    eval (coordinates g) (load j S) = log2 (g.mass j S) := by
  rw [load, eval_basis]
  have hdiv : (33 * j.val + 1 + (encode S).val) / 33 = j.val := by omega
  have hmod : (33 * j.val + 1 + (encode S).val) % 33 = 1 + (encode S).val := by omega
  have h1 : 1 + (encode S).val ≠ 0 := by omega
  have h2 : 1 + (encode S).val - 1 = (encode S).val := by omega
  simp [coordinates, hdiv, hmod, h1, h2, decode_encode]

@[simp] theorem eval_weight (j : Resource) (i : Player) :
    eval (coordinates g) (weight j i) = log2 (g.weight i j) := by
  rw [weight, eval_load]
  simp [Game.mass]

theorem mass_pos (j : Resource) {S : Finset Player} (hs : S.Nonempty) :
    0 < g.mass j S := Finset.sum_pos (fun i _ => g.weight_pos i j) hs

theorem mass_insert (j : Resource) {S : Finset Player} {i : Player} (hi : i ∉ S) :
    g.mass j (insert i S) = g.mass j S + g.weight i j := by
  rw [Game.mass, Finset.sum_insert hi, add_comm]
  rfl

theorem eval_gain (s : Profile) (i : Player) (j : Resource) (hne : j ≠ s i) :
    eval (coordinates g) (gain s i j) =
      log2 (g.deviationPayoff s i j) - log2 (g.payoff s i) := by
  have hout : i ∉ users s j := by simp [users, hne.symm]
  simp only [gain, eval_sub, eval_add, eval_weight, eval_load, eval_prize, mass_insert g j hout]
  unfold Game.deviationPayoff Game.payoff log2
  rw [Real.logb_div (mul_pos (g.reward_pos (s i)) (g.weight_pos i (s i))).ne'
        (g.load_pos_of_choice s i).ne',
      Real.logb_div (mul_pos (g.reward_pos j) (g.weight_pos i j)).ne'
        (g.destination_pos s i j).ne',
      Real.logb_mul (g.reward_pos (s i)).ne' (g.weight_pos i (s i)).ne',
      Real.logb_mul (g.reward_pos j).ne' (g.weight_pos i j).ne']
  rfl

theorem gain_positive {s : Profile} {i : Player} {j : Resource} (hne : j ≠ s i)
    (h : g.backgroundPayoff 0 s i < g.backgroundDeviationPayoff 0 s i j) :
    0 < eval (coordinates g) (gain s i j) := by
  rw [eval_gain g s i j hne]
  have hu : g.payoff s i < g.deviationPayoff s i j := by
    simpa [Game.backgroundPayoff, Game.backgroundDeviationPayoff, Game.payoff,
      Game.deviationPayoff] using h
  exact sub_pos.mpr (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (div_pos (mul_pos (g.reward_pos _) (g.weight_pos _ _)) (g.load_pos_of_choice s i)) hu)

theorem gain_negative {s : Profile} {i : Player} {j : Resource} (hne : j ≠ s i)
    (h : g.backgroundDeviationPayoff 0 s i j < g.backgroundPayoff 0 s i) :
    eval (coordinates g) (gain s i j) < 0 := by
  rw [eval_gain g s i j hne]
  have hu : g.deviationPayoff s i j < g.payoff s i := by
    simpa [Game.backgroundPayoff, Game.backgroundDeviationPayoff, Game.payoff,
      Game.deviationPayoff] using h
  exact sub_neg.mpr (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (div_pos (mul_pos (g.reward_pos _) (g.weight_pos _ _)) (g.destination_pos s i j)) hu)

/-- Four disjunctions shared by ordinary and cross-column contractions. -/
theorem signs {x : Point} {a b p q : Row} (d : Direction) {t u v : ℝ} (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (ha : eval x a = log2 u) (hb : eval x b = log2 v)
    (hp : eval x p = log2 (t + u)) (hq : eval x q = log2 (t + v)) :
    Positive x (differences d a b p q) := by
  have cmp : (0 < log2 (t + u) - log2 (t + v) ∧
        log2 (t + u) - log2 (t + v) < log2 u - log2 v) ∨
      (0 < log2 (t + v) - log2 (t + u) ∧
        log2 (t + v) - log2 (t + u) < log2 v - log2 u) := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hpos := loaded_difference_implications ht hv hu
      have hz := hpos.1 (sub_pos.mpr (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hu h))
      exact Or.inr ⟨hz, hpos.2.1 hz⟩
    · have hpos := loaded_difference_implications ht hu hv
      have hz := hpos.1 (sub_pos.mpr (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hv h))
      exact Or.inl ⟨hz, hpos.2.1 hz⟩
  cases d <;> simp [Positive, differences, ha, hb, hp, hq] <;>
    rcases cmp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> first | left; linarith | right; linarith

end Ponds.Menus.FiveLog
