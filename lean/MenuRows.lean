import MenuTemplates
import FourPlayersManyLog
import FourPlayersThreeAtoms

/-!
Input comparisons in negative1215/trace.py. For each of the three resources
the 21 entries are the log reward, four log weights, and the 16 log loads
including the positive background. Normalizing constants cancel in differences.
-/

namespace Ponds.Menus.Log

open Certificates FourPlayersLog
open FourPlayersThree (encodeMask decodeMask decode_encode)

abbrev Player := Fin 4
abbrev Resource := Fin 3
abbrev Profile := Player → Resource
abbrev Point := Fin 63 → ℝ

/-- Keeping track of the support avoids evaluating every coefficient in the kernel. -/
inductive Row where
  | basis (k : Fin 63)
  | plus (a b : Row)
  | minus (a b : Row)

instance : Add Row := ⟨Row.plus⟩
instance : Sub Row := ⟨Row.minus⟩

def Row.coeff : Row → Fin 63 → ℤ
  | .basis k, i => if i = k then 1 else 0
  | .plus a b, i => a.coeff i + b.coeff i
  | .minus a b, i => a.coeff i - b.coeff i

def Row.support : Row → List (Fin 63)
  | .basis k => [k]
  | .plus a b | .minus a b => a.support ++ b.support

theorem Row.coeff_zero (a : Row) (i : Fin 63) (hi : i ∉ a.support) : a.coeff i = 0 := by
  induction a with
  | basis k => simp [support] at hi; simp [coeff, hi]
  | plus a b ha hb | minus a b ha hb =>
    simp [support] at hi
    simp [coeff, ha hi.1, hb hi.2]

def eval (x : Point) (a : Row) : ℝ := WeightedRow.evaluate a.coeff x

@[simp] theorem eval_basis (k) (x : Point) : eval x (.basis k) = x k := by
  simp [eval, WeightedRow.evaluate, Row.coeff, ite_mul]

@[simp] theorem eval_add (a b : Row) (x : Point) : eval x (a + b) = eval x a + eval x b := by
  change eval x (.plus a b) = _
  simp [eval, WeightedRow.evaluate, Row.coeff, add_mul, Finset.sum_add_distrib]

@[simp] theorem eval_sub (a b : Row) (x : Point) : eval x (a - b) = eval x a - eval x b := by
  change eval x (.minus a b) = _
  simp [eval, WeightedRow.evaluate, Row.coeff, sub_mul, Finset.sum_sub_distrib]

def prize (j : Resource) : Row := .basis ⟨21 * j.val, by omega⟩
def weight (j : Resource) (i : Player) : Row := .basis ⟨21 * j.val + 1 + i.val, by omega⟩
def load (j : Resource) (S : Finset Player) : Row :=
  .basis ⟨21 * j.val + 5 + (encodeMask S).val, by omega⟩

def gain (s : Profile) (i : Player) (j : Resource) : Row :=
  prize j + weight j i - load j (insert i (users s j)) -
    (prize (s i) + weight (s i) i - load (s i) (users s (s i)))

inductive Direction where
  | pos | neg | upper | lower

def differences (d : Direction) (u v p q : Row) : List Row :=
  match d with
  | .pos => [v - u, p - q]
  | .neg => [u - v, q - p]
  | .upper => [v - u, (u - v) - (p - q)]
  | .lower => [u - v, (p - q) - (u - v)]

def deviations (M : Menu 4) (s : Profile) : List (Player × Resource) :=
  (List.finRange 4).flatMap fun i =>
    ((List.finRange 3).filter fun j => decide (j ∈ M i ∧ j ≠ s i)).map (i, ·)

@[simp] theorem mem_deviations {M : Menu 4} {s : Profile} {i j} :
    (i, j) ∈ deviations M s ↔ j ∈ M i ∧ j ≠ s i := by
  simp [deviations]

inductive Shape where
  | prizes (a b : Resource)
  | weights (i k : Player)
  | growth (j : Resource) (S : Finset Player) (i : Player)
  | submodular (j : Resource) (S : Finset Player) (i k : Player)
  | singleton (j : Resource) (S : Finset Player) (i k : Player) (d : Direction)
  | common (j : Resource) (S T : Finset Player) (i : Player) (d : Direction)
  | profile (s : Profile)

def Shape.Valid (c : Codes 4) : Shape → Prop
  | .prizes a b => a < b ∧ absent (rows c) a = absent (rows c) b
  | .weights i k => i < k ∧ c i = c k
  | .growth _ S i => i ∉ S
  | .submodular _ S i k | .singleton _ S i k _ => i ≠ k ∧ i ∉ S ∧ k ∉ S
  | .common _ S T i _ => S ≠ T ∧ i ∉ S ∧ i ∉ T
  | .profile s => ∀ i, s i ∈ rows c i

instance (c : Codes 4) (a : Shape) : Decidable (a.Valid c) := by
  cases a <;> unfold Shape.Valid <;> infer_instance

def Shape.comparisons (c : Codes 4) : Shape → List Row
  | .prizes a b => [prize a - prize b]
  | .weights i k => [weight (first (c i)) i - weight (first (c i)) k]
  | .growth j S i => [load j (insert i S) - load j S]
  | .submodular j S i k =>
      [load j (insert i S) + load j (insert k S) - (load j S + load j (insert k (insert i S)))]
  | .singleton j S i k d =>
      differences d (weight j i) (weight j k) (load j (insert i S)) (load j (insert k S))
  | .common j S T i d =>
      differences d (load j S) (load j T) (load j (insert i S)) (load j (insert i T))
  | .profile s => (deviations (rows c) s).map fun ij => gain s ij.1 ij.2

def Positive (x : Point) (rs : List Row) : Prop := ∃ r ∈ rs, 0 < eval x r

section Values

variable (g : Game 4 3) (bg : Resource → ℝ)

noncomputable def total (j : Resource) (S : Finset Player) : ℝ := bg j + g.mass j S

noncomputable def coordinates (a : Fin 63) : ℝ :=
  let j : Resource := ⟨a.val / 21, by omega⟩
  if a.val % 21 = 0 then log2 (g.reward j)
  else if h : a.val % 21 < 5 then log2 (g.weight ⟨a.val % 21 - 1, by omega⟩ j)
  else log2 (total g bg j (decodeMask ⟨a.val % 21 - 5, by omega⟩))

@[simp] theorem eval_prize (j : Resource) :
    eval (coordinates g bg) (prize j) = log2 (g.reward j) := by
  rw [prize, eval_basis]
  have hdiv : 21 * j.val / 21 = j.val := by omega
  have hmod : 21 * j.val % 21 = 0 := by omega
  simp [coordinates, hdiv, hmod]

@[simp] theorem eval_weight (j : Resource) (i : Player) :
    eval (coordinates g bg) (weight j i) = log2 (g.weight i j) := by
  rw [weight, eval_basis]
  have hdiv : (21 * j.val + 1 + i.val) / 21 = j.val := by omega
  have hmod : (21 * j.val + 1 + i.val) % 21 = 1 + i.val := by omega
  have h1 : 1 + i.val ≠ 0 := by omega
  have h2 : 1 + i.val < 5 := by omega
  have h3 : 1 + i.val - 1 = i.val := by omega
  simp [coordinates, hdiv, hmod, h1, h2, h3]

@[simp] theorem eval_load (j : Resource) (S : Finset Player) :
    eval (coordinates g bg) (load j S) = log2 (total g bg j S) := by
  rw [load, eval_basis]
  have hdiv : (21 * j.val + 5 + (encodeMask S).val) / 21 = j.val := by omega
  have hmod : (21 * j.val + 5 + (encodeMask S).val) % 21 = 5 + (encodeMask S).val := by omega
  have h1 : 5 + (encodeMask S).val ≠ 0 := by omega
  have h2 : ¬ 5 + (encodeMask S).val < 5 := by omega
  have h3 : 5 + (encodeMask S).val - 5 = (encodeMask S).val := by omega
  simp [coordinates, hdiv, hmod, h1, h2, h3, decode_encode]

theorem total_insert (j : Resource) (S : Finset Player) (i : Player) (hi : i ∉ S) :
    total g bg j (insert i S) = total g bg j S + g.weight i j := by
  unfold total Game.mass
  rw [Finset.sum_insert hi, add_comm (g.weight i j), add_assoc]

theorem total_pos (hb : ∀ j, 0 < bg j) (j : Resource) (S : Finset Player) :
    0 < total g bg j S :=
  add_pos_of_pos_of_nonneg (hb j) (Finset.sum_nonneg fun i _ => (g.weight_pos i j).le)

theorem eval_gain (hb : ∀ j, 0 < bg j) (s : Profile) (i : Player) (j : Resource)
    (hne : j ≠ s i) : eval (coordinates g bg) (gain s i j) =
      log2 (g.backgroundDeviationPayoff bg s i j) - log2 (g.backgroundPayoff bg s i) := by
  have hout : i ∉ users s j := by simp [users, hne.symm]
  have hcur := total_pos g bg hb (s i) (users s (s i))
  have hdst := add_pos (total_pos g bg hb j (users s j)) (g.weight_pos i j)
  simp only [gain, eval_sub, eval_add, eval_weight, eval_load, eval_prize,
    total_insert g bg j _ i hout]
  change _ = Real.logb 2 (g.reward j * g.weight i j / (total g bg j (users s j) + g.weight i j)) -
    Real.logb 2 (g.reward (s i) * g.weight i (s i) / total g bg (s i) (users s (s i)))
  rw [Real.logb_div (mul_pos (g.reward_pos (s i)) (g.weight_pos i (s i))).ne' hcur.ne',
      Real.logb_div (mul_pos (g.reward_pos j) (g.weight_pos i j)).ne' hdst.ne',
      Real.logb_mul (g.reward_pos (s i)).ne' (g.weight_pos i (s i)).ne',
      Real.logb_mul (g.reward_pos j).ne' (g.weight_pos i j).ne']

theorem gain_positive (hb : ∀ j, 0 < bg j) {s : Profile} {i : Player} {j : Resource}
    (hne : j ≠ s i) (h : g.backgroundPayoff bg s i < g.backgroundDeviationPayoff bg s i j) :
    0 < eval (coordinates g bg) (gain s i j) := by
  rw [eval_gain g bg hb s i j hne]
  exact sub_pos.mpr (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (div_pos (mul_pos (g.reward_pos _) (g.weight_pos _ _)) (total_pos g bg hb _ (users s (s i)))) h)

theorem gain_negative (hb : ∀ j, 0 < bg j) {s : Profile} {i : Player} {j : Resource}
    (hne : j ≠ s i) (h : g.backgroundDeviationPayoff bg s i j < g.backgroundPayoff bg s i) :
    eval (coordinates g bg) (gain s i j) < 0 := by
  rw [eval_gain g bg hb s i j hne]
  exact sub_neg.mpr (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (div_pos (mul_pos (g.reward_pos _) (g.weight_pos _ _))
      (add_pos (total_pos g bg hb _ (users s j)) (g.weight_pos i j))) h)

private theorem signs {x : Point} {a b p q : Row} (d : Direction) {t u v : ℝ} (ht : 0 < t)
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

theorem basic (hb : ∀ j, 0 < bg j) {c : Codes 4} (ord : Ordered g c)
    (obs : Obstruction g bg (rows c)) (a : Shape) (ha : a.Valid c) :
    Positive (coordinates g bg) (a.comparisons c) := by
  cases a with
  | prizes j k =>
    obtain ⟨lt, he⟩ := ha
    simpa [Positive, Shape.comparisons] using Real.logb_lt_logb
      (by norm_num : (1 : ℝ) < 2) (g.reward_pos k) (ord.rewards j k lt he)
  | weights i k =>
    obtain ⟨lt, he⟩ := ha
    simpa [Positive, Shape.comparisons] using Real.logb_lt_logb
      (by norm_num : (1 : ℝ) < 2) (g.weight_pos k (first (c i))) (ord.weights i k lt he)
  | growth j S i =>
    change i ∉ S at ha
    simpa [Positive, Shape.comparisons, total_insert g bg j S i ha] using
      inclusion_increases_load (total_pos g bg hb j S) (g.weight_pos i j)
  | submodular j S i k =>
    obtain ⟨hne, hi, hk⟩ := ha
    have hk' : k ∉ insert i S := by simp [hne.symm, hk]
    simpa [Positive, Shape.comparisons, total_insert g bg j (insert i S) k hk',
      total_insert g bg j S i hi, total_insert g bg j S k hk] using
      submodular_load (total_pos g bg hb j S) (g.weight_pos i j) (g.weight_pos k j)
  | singleton j S i k d =>
    obtain ⟨hne, hi, hk⟩ := ha
    exact signs d (total_pos g bg hb j S) (g.weight_pos i j) (g.weight_pos k j)
      ((obs.general.weights j).ne hne) (eval_weight _ _ _ _) (eval_weight _ _ _ _)
      (by rw [eval_load, total_insert g bg j S i hi])
      (by rw [eval_load, total_insert g bg j S k hk])
  | common j S T i d =>
    obtain ⟨hne, hi, hk⟩ := ha
    have hdiff : total g bg j S ≠ total g bg j T :=
      fun he => hne (obs.general.sums j (add_left_cancel he))
    exact signs d (g.weight_pos i j) (total_pos g bg hb j S) (total_pos g bg hb j T)
      hdiff (eval_load _ _ _ _) (eval_load _ _ _ _)
      (by rw [eval_load, total_insert g bg j S i hi, add_comm])
      (by rw [eval_load, total_insert g bg j T i hk, add_comm])
  | profile s =>
    have h : ¬ ∀ i j, j ∈ rows c i → j ≠ s i →
        g.backgroundDeviationPayoff bg s i j ≤ g.backgroundPayoff bg s i :=
      fun he => obs.failure ⟨s, ha, he⟩
    push_neg at h
    obtain ⟨i, j, hj, hne, hbetter⟩ := h
    exact ⟨gain s i j, List.mem_map.mpr ⟨(i, j), mem_deviations.mpr ⟨hj, hne⟩, rfl⟩,
      gain_positive g bg hb hne hbetter⟩

end Values
end Ponds.Menus.Log
