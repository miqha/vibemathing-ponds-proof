import Certificates
import FourPlayersManyLog
import FivePlayersSubgames

/-!
The direct three-player certificate in experiments/negative1215/three_direct.py.
Each resource has twelve coordinates: its log reward, three log weights and
eight log loads, including the background in every load. This keeps all
differences invariant under the normalizations in the source formula.
-/

namespace Ponds.FivePlayers.ThreeCertificate

open Certificates FourPlayersLog

abbrev Action := Fin 3
abbrev Free := Fin 3
abbrev Assignment := Free → Action
abbrev Row := Fin 36 → ℤ
abbrev Point := Fin 36 → ℝ

def encode (S : Finset Free) : Fin 8 :=
  ⟨(if (0 : Free) ∈ S then 1 else 0) + (if (1 : Free) ∈ S then 2 else 0) +
    (if (2 : Free) ∈ S then 4 else 0), by split <;> split <;> split <;> decide⟩

def decode (n : ℕ) : Finset Free := Finset.univ.filter fun i => n.testBit i.val

private theorem decode_encode (S : Finset Free) : decode (encode S).val = S := by
  ext i
  fin_cases i <;> by_cases h0 : (0 : Free) ∈ S <;> by_cases h1 : (1 : Free) ∈ S <;>
    by_cases h2 : (2 : Free) ∈ S <;> simp [encode, decode, h0, h1, h2] <;> decide

def basis (k : Fin 36) : Row := fun l => if l = k then 1 else 0

def reward (j : Action) : Row := basis ⟨12 * j.val, by omega⟩
def weight (j : Action) (i : Free) : Row := basis ⟨12 * j.val + 1 + i.val, by omega⟩
def load (j : Action) (S : Finset Free) : Row :=
  basis ⟨12 * j.val + 4 + (encode S).val, by omega⟩

def gain (s : Assignment) (i : Free) (j : Action) : Row :=
  reward j + weight j i - load j (insert i (users s j)) -
    (reward (s i) + weight (s i) i - load (s i) (users s (s i)))

inductive Direction where
  | pos | neg | upper | lower

def differences (d : Direction) (x z : Row) : List Row :=
  match d with
  | .pos => [0 - x, z]
  | .neg => [x, 0 - z]
  | .upper => [0 - x, x - z]
  | .lower => [x, z - x]

/-- In a contraction, false compares single weights with loaded weights.
True compares loads including the background, before and after adding S. -/
inductive Shape where
  | prizes (a b : Action)
  | weights (i k : Free)
  | growth (j : Action) (S : Finset Free) (i : Free)
  | submodular (j : Action) (S : Finset Free) (i k : Free)
  | contract (j : Action) (S : Finset Free) (i k : Free) (background : Bool) (d : Direction)
  | profile (s : Assignment)

def Shape.Valid : Shape → Prop
  | .prizes a b => a < b
  | .weights i k => i < k
  | .growth _ S i => i ∉ S
  | .submodular _ S i k => i ≠ k ∧ i ∉ S ∧ k ∉ S
  | .contract _ S i k b _ => i ≠ k ∧ i ∉ S ∧ k ∉ S ∧ (b = true → S.Nonempty)
  | .profile _ => True

instance (s : Shape) : Decidable s.Valid := by
  cases s <;> unfold Shape.Valid <;> infer_instance

def Shape.rows : Shape → List Row
  | .prizes a b => [reward a - reward b]
  | .weights i k => [weight 0 i - weight 0 k]
  | .growth j S i => [load j (insert i S) - load j S]
  | .submodular j S i k =>
      [load j (insert i S) + load j (insert k S) - (load j S + load j (insert k (insert i S)))]
  | .contract j S i k b d =>
      differences d (if b then load j {i} - load j {k} else weight j i - weight j k)
        (load j (insert i S) - load j (insert k S))
  | .profile s =>
      (List.finRange 3).flatMap fun i =>
        ((List.finRange 3).filter fun j => j != s i).map (gain s i)

def Positive (x : Point) (rows : List Row) : Prop :=
  ∃ r ∈ rows, 0 < WeightedRow.evaluate r x

def Necessary (x : Point) : Prop := ∀ a : Shape, a.Valid → Positive x a.rows

section Values

variable (g : Game 3 3) (bg : Action → ℝ)

def total (j : Action) (S : Finset Free) : ℝ := bg j + coalitionLoad g j S

noncomputable def coordinates (c : Fin 36) : ℝ :=
  let j : Action := ⟨c.val / 12, by omega⟩
  if c.val % 12 = 0 then log2 (g.reward j)
  else if h : c.val % 12 < 4 then log2 (g.weight ⟨c.val % 12 - 1, by omega⟩ j)
  else log2 (total g bg j (decode (c.val % 12 - 4)))

private theorem eval_basis (k : Fin 36) (x : Point) :
    WeightedRow.evaluate (basis k) x = x k := by
  simp [WeightedRow.evaluate, basis, ite_mul]

@[simp] private theorem eval_reward (j : Action) :
    WeightedRow.evaluate (reward j) (coordinates g bg) = log2 (g.reward j) := by
  rw [reward, eval_basis]
  have hdiv : 12 * j.val / 12 = j.val := by omega
  have hmod : 12 * j.val % 12 = 0 := by omega
  simp [coordinates, hdiv, hmod]

@[simp] private theorem eval_weight (j : Action) (i : Free) :
    WeightedRow.evaluate (weight j i) (coordinates g bg) = log2 (g.weight i j) := by
  rw [weight, eval_basis]
  have hdiv : (12 * j.val + 1 + i.val) / 12 = j.val := by omega
  have hmod : (12 * j.val + 1 + i.val) % 12 = 1 + i.val := by omega
  have h1 : 1 + i.val ≠ 0 := by omega
  have h2 : 1 + i.val < 4 := by omega
  have h3 : 1 + i.val - 1 = i.val := by omega
  simp [coordinates, hdiv, hmod, h1, h2, h3]

@[simp] private theorem eval_load (j : Action) (S : Finset Free) :
    WeightedRow.evaluate (load j S) (coordinates g bg) = log2 (total g bg j S) := by
  rw [load, eval_basis]
  have hdiv : (12 * j.val + 4 + (encode S).val) / 12 = j.val := by omega
  have hmod : (12 * j.val + 4 + (encode S).val) % 12 = 4 + (encode S).val := by omega
  have h1 : 4 + (encode S).val ≠ 0 := by omega
  have h2 : ¬ 4 + (encode S).val < 4 := by omega
  have h3 : 4 + (encode S).val - 4 = (encode S).val := by omega
  simp [coordinates, hdiv, hmod, h1, h2, h3, decode_encode]

@[simp] private theorem eval_add (a b : Row) (x : Point) :
    WeightedRow.evaluate (a + b) x = WeightedRow.evaluate a x + WeightedRow.evaluate b x := by
  simp [WeightedRow.evaluate, add_mul, Finset.sum_add_distrib]

@[simp] private theorem eval_sub (a b : Row) (x : Point) :
    WeightedRow.evaluate (a - b) x = WeightedRow.evaluate a x - WeightedRow.evaluate b x := by
  simp [WeightedRow.evaluate, sub_mul, Finset.sum_sub_distrib]

@[simp] private theorem eval_zero (x : Point) : WeightedRow.evaluate (0 : Row) x = 0 := by
  simp [WeightedRow.evaluate]

@[simp] private theorem eval_neg (a : Row) (x : Point) :
    WeightedRow.evaluate (-a) x = -WeightedRow.evaluate a x := by
  simp [WeightedRow.evaluate, Finset.sum_neg_distrib]

private theorem total_insert (j : Action) (S : Finset Free) (i : Free) (hi : i ∉ S) :
    total g bg j (insert i S) = total g bg j S + g.weight i j := by
  unfold total coalitionLoad
  rw [Finset.sum_insert hi, add_comm (g.weight i j), add_assoc]

private theorem total_pos (hb : ∀ j, 0 < bg j) (j : Action) (S : Finset Free) :
    0 < total g bg j S :=
  add_pos_of_pos_of_nonneg (hb j) (Finset.sum_nonneg fun i _ => (g.weight_pos i j).le)

private theorem strict_contract {t u v : ℝ} (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hne : u ≠ v) :
    let x := log2 u - log2 v
    let z := log2 (t + u) - log2 (t + v)
    (0 < z ∧ z < x) ∨ (z < 0 ∧ x < z) := by
  dsimp only
  rcases lt_or_gt_of_ne hne with h | h
  · have hpos := (loaded_difference_implications ht hv hu)
    have h₁ := hpos.1 (sub_pos.mpr (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hu h))
    have h₂ := hpos.2.1 h₁
    exact Or.inr ⟨by linarith only [h₁], by linarith only [h₂]⟩
  · have hpos := loaded_difference_implications ht hu hv
    have h₁ := hpos.1 (sub_pos.mpr (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hv h))
    exact Or.inl ⟨h₁, hpos.2.1 h₁⟩

private theorem four_signs (x : Point) (a b : Row) (d : Direction)
    (h : (0 < WeightedRow.evaluate b x ∧ WeightedRow.evaluate b x < WeightedRow.evaluate a x) ∨
      (WeightedRow.evaluate b x < 0 ∧ WeightedRow.evaluate a x < WeightedRow.evaluate b x)) :
    Positive x (differences d a b) := by
  cases d <;> simp [Positive, differences] <;>
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> first | left; linarith | right; linarith

private theorem gain_positive (hb : ∀ j, 0 < bg j) (s : Assignment) (i : Free)
    (j : Action) (hne : j ≠ s i)
    (h : g.backgroundPayoff bg s i < g.backgroundDeviationPayoff bg s i j) :
    0 < WeightedRow.evaluate (gain s i j) (coordinates g bg) := by
  have hout : i ∉ users s j := by simp [users, hne.symm]
  have hcur := total_pos g bg hb (s i) (users s (s i))
  have hdst := add_pos (total_pos g bg hb j (users s j)) (g.weight_pos i j)
  change g.reward (s i) * g.weight i (s i) / total g bg (s i) (users s (s i)) <
    g.reward j * g.weight i j / (total g bg j (users s j) + g.weight i j) at h
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (div_pos (mul_pos (g.reward_pos (s i)) (g.weight_pos i (s i))) hcur) h
  rw [Real.logb_div (mul_pos (g.reward_pos (s i)) (g.weight_pos i (s i))).ne' hcur.ne',
      Real.logb_div (mul_pos (g.reward_pos j) (g.weight_pos i j)).ne' hdst.ne',
      Real.logb_mul (g.reward_pos (s i)).ne' (g.weight_pos i (s i)).ne',
      Real.logb_mul (g.reward_pos j).ne' (g.weight_pos i j).ne'] at hlog
  simp only [gain, eval_sub, eval_add, eval_weight, eval_load, eval_reward,
    total_insert g bg j _ i hout, sub_pos]
  exact hlog

theorem necessary_of_ordered (hb : ∀ j, 0 < bg j)
    (hr : StrictAnti g.reward) (hw : StrictAnti (fun i => g.weight i 0))
    (hd : ∀ j, Function.Injective (fun i => g.weight i j))
    (hn : ¬ g.HasRestrictedNash bg (fun _ => Finset.univ)) :
    Necessary (coordinates g bg) := by
  intro a ha
  cases a with
  | prizes j k =>
    simpa [Positive, Shape.rows] using Real.logb_lt_logb
      (by norm_num : (1 : ℝ) < 2) (g.reward_pos k) (hr ha)
  | weights i k =>
    simpa [Positive, Shape.rows] using Real.logb_lt_logb
      (by norm_num : (1 : ℝ) < 2) (g.weight_pos k 0) (hw ha)
  | growth j S i =>
    change i ∉ S at ha
    simpa [Positive, Shape.rows, total_insert g bg j S i ha] using
      inclusion_increases_load (total_pos g bg hb j S) (g.weight_pos i j)
  | submodular j S i k =>
    obtain ⟨hne, hi, hk⟩ := ha
    have hk' : k ∉ insert i S := by simp [hne.symm, hk]
    simpa [Positive, Shape.rows, total_insert g bg j (insert i S) k hk',
      total_insert g bg j S i hi, total_insert g bg j S k hk] using
      submodular_load (total_pos g bg hb j S) (g.weight_pos i j) (g.weight_pos k j)
  | contract j S i k b d =>
    obtain ⟨hne, hi, hk, hS⟩ := ha
    have hdiff : g.weight i j ≠ g.weight k j := (hd j).ne hne
    unfold Shape.rows
    apply four_signs
    cases b
    · simp only [Bool.false_eq_true, if_false, eval_sub, eval_load, eval_weight,
        total_insert g bg j S i hi, total_insert g bg j S k hk]
      exact strict_contract (total_pos g bg hb j S) (g.weight_pos i j) (g.weight_pos k j) hdiff
    · have hp : 0 < coalitionLoad g j S :=
        Finset.sum_pos (fun l _ => g.weight_pos l j) (hS rfl)
      have hd' : bg j + g.weight i j ≠ bg j + g.weight k j :=
        fun he => hdiff (add_left_cancel he)
      have h := strict_contract hp (add_pos (hb j) (g.weight_pos i j))
        (add_pos (hb j) (g.weight_pos k j)) hd'
      have hs (l : Free) : total g bg j {l} = bg j + g.weight l j := by
        simp [total, coalitionLoad]
      have ht (l : Free) : total g bg j S + g.weight l j =
          coalitionLoad g j S + (bg j + g.weight l j) := by unfold total; ring
      simpa only [if_true, eval_sub, eval_load, hs, total_insert g bg j S i hi,
        total_insert g bg j S k hk, ht] using h
  | profile s =>
    have h : ¬ ∀ i j, j ≠ s i →
        g.backgroundDeviationPayoff bg s i j ≤ g.backgroundPayoff bg s i := by
      exact fun he => hn ⟨s, fun _ => Finset.mem_univ _, fun i j _ => he i j⟩
    push_neg at h
    obtain ⟨i, j, hne, hbetter⟩ := h
    refine ⟨gain s i j, ?_, gain_positive g bg hb s i j hne hbetter⟩
    exact List.mem_flatMap.mpr ⟨i, by simp, List.mem_map.mpr ⟨j, by simp [hne], rfl⟩⟩

end Values
end Ponds.FivePlayers.ThreeCertificate
