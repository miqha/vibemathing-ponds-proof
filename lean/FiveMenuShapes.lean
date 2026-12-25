import FiveMenuRows

/-! Conditions of the eight five-player menu formulae. In modes with
weak inequalities we prove the corresponding stronger, strict alternatives
in the game in general position. -/

namespace Ponds.Menus.FiveLog

open FourPlayersLog Certificates.PackedRows.Row
open Log (Direction)

inductive Shape where
  | prizes (a b : Resource)
  | weights (i k : Player)
  | growth (j : Resource) (S : Finset Player) (i : Player)
  | submodular (j : Resource) (S : Finset Player) (i k : Player)
  | singleton (j : Resource) (S : Finset Player) (i k : Player) (d : Direction)
  | common (j : Resource) (S T : Finset Player) (i : Player) (d : Direction)
  | ratio (j k : Resource) (i a b : Player) (d : Direction)
  | profile (s : Profile)
  | arrow (s t : Profile) (i : Player) (k : Resource)
  | triangle (s : Profile) (i : Player) (forward : Bool)

def Shape.Valid (c : Codes 5) : Shape → Prop
  | .prizes a b => a < b ∧ absent (rows c) a = absent (rows c) b
  | .weights i k => i < k ∧ c i = c k
  | .growth _ S i => S.Nonempty ∧ i ∉ S
  | .submodular _ S i k | .singleton _ S i k _ => S.Nonempty ∧ i ≠ k ∧ i ∉ S ∧ k ∉ S
  | .common _ S T i _ => S.Nonempty ∧ T.Nonempty ∧ S ≠ T ∧ i ∉ S ∧ i ∉ T
  | .ratio j k i a b _ => j ≠ k ∧ i ≠ a ∧ i ≠ b
  | .profile s => ∀ i, s i ∈ rows c i
  | .arrow s t i k =>
      k ≠ s i ∧ t i = s i ∧ users s (s i) ⊆ users t (s i) ∧ users t k ⊆ users s k
  | .triangle s i _ => s i = 0

instance (c : Codes 5) (a : Shape) : Decidable (a.Valid c) := by
  cases a <;> unfold Shape.Valid <;> infer_instance

def ratioRow (j : Resource) (i a : Player) : Row := weight j i - weight j a
def joinedRow (j : Resource) (i a : Player) : Row := load j {i, a} - weight j a

def triangleRows (s : Profile) (i : Player) (forward : Bool) : List Row :=
  let u := gain s i 1
  let v := gain (Function.update s i 1) i 2
  let w := gain s i 2
  if forward then [opposite u, opposite v, w] else [u, v, opposite w]

def Shape.comparisons (c : Codes 5) : Shape → List Row
  | .prizes a b => [prize a - prize b]
  | .weights i k => [weight (first (c i)) i - weight (first (c i)) k]
  | .growth j S i => [load j (insert i S) - load j S]
  | .submodular j S i k =>
      [load j (insert i S) + load j (insert k S) - (load j S + load j (insert k (insert i S)))]
  | .singleton j S i k d =>
      differences d (weight j i) (weight j k) (load j (insert i S)) (load j (insert k S))
  | .common j S T i d =>
      differences d (load j S) (load j T) (load j (insert i S)) (load j (insert i T))
  | .ratio j k i a b d =>
      differences d (ratioRow j i a) (ratioRow k i b) (joinedRow j i a) (joinedRow k i b)
  | .profile s => (deviations (rows c) s).map fun ij => gain s ij.1 ij.2
  | .arrow s t i k => [opposite (gain s i k), gain t i k]
  | .triangle s i f => triangleRows s i f

variable (g : Game 5 3)

private theorem ratio_value (j : Resource) (i a : Player) :
    eval (coordinates g) (ratioRow j i a) = log2 (g.weight i j / g.weight a j) := by
  rw [ratioRow, eval_sub, eval_weight, eval_weight]
  exact (Real.logb_div (g.weight_pos i j).ne' (g.weight_pos a j).ne').symm

private theorem joined_value (j : Resource) {i a : Player} (hi : i ≠ a) :
    eval (coordinates g) (joinedRow j i a) = log2 (1 + g.weight i j / g.weight a j) := by
  have hm : g.mass j {i, a} = g.weight i j + g.weight a j := by
    simp [Game.mass, Finset.sum_pair hi]
  rw [joinedRow, eval_sub, eval_load, eval_weight, hm,
    ← Real.logb_div (add_pos (g.weight_pos i j) (g.weight_pos a j)).ne'
      (g.weight_pos a j).ne', add_div, div_self (g.weight_pos a j).ne', add_comm]

private theorem ratio_signs (gp : g.GeneralPosition 0)
    {j k : Resource} {i a b : Player} (d : Direction)
    (hj : j ≠ k) (ha : i ≠ a) (hb : i ≠ b) :
    Positive (coordinates g) (differences d (ratioRow j i a) (ratioRow k i b)
      (joinedRow j i a) (joinedRow k i b)) := by
  have ne : g.weight i j / g.weight a j ≠ g.weight i k / g.weight b k := by
    simpa [Game.mass] using gp.ratio_ne (i := i) (S := {a}) (T := {b}) hj
      (by simp [ha]) (by simp [hb]) (by simp) (by simp)
  exact signs d (show (0 : ℝ) < 1 by norm_num)
    (div_pos (g.weight_pos i j) (g.weight_pos a j))
    (div_pos (g.weight_pos i k) (g.weight_pos b k)) ne
    (ratio_value _ _ _ _) (ratio_value _ _ _ _) (joined_value g j ha) (joined_value g k hb)

private theorem arrow_sound (gp : g.GeneralPosition 0) {s t : Profile}
    {i : Player} {k : Resource} (hne : k ≠ s i) (same : t i = s i)
    (more : users s (s i) ⊆ users t (s i)) (less : users t k ⊆ users s k) :
    Positive (coordinates g) [opposite (gain s i k), gain t i k] := by
  rcases lt_or_gt_of_ne (gp.payoffs s i k hne) with h | h
  · have hc : g.backgroundPayoff 0 t i ≤ g.backgroundPayoff 0 s i := by
      simp only [Game.backgroundPayoff, same, Pi.zero_apply, zero_add]
      exact div_le_div_of_nonneg_left (mul_pos (g.reward_pos _) (g.weight_pos _ _)).le
        (g.load_pos_of_choice s i)
        (Finset.sum_le_sum_of_subset_of_nonneg more (fun a _ _ => (g.weight_pos a _).le))
    have ht : g.backgroundDeviationPayoff 0 s i k ≤ g.backgroundDeviationPayoff 0 t i k := by
      simp only [Game.backgroundDeviationPayoff, Pi.zero_apply, zero_add]
      exact div_le_div_of_nonneg_left (mul_pos (g.reward_pos _) (g.weight_pos _ _)).le
        (g.destination_pos t i k) (add_le_add_right
          (Finset.sum_le_sum_of_subset_of_nonneg less (fun a _ _ => (g.weight_pos a k).le)) _)
    exact ⟨gain t i k, by simp, gain_positive g (by rwa [same]) ((hc.trans_lt h).trans_le ht)⟩
  · exact ⟨opposite (gain s i k), by simp, by simpa [opposite] using gain_negative g hne h⟩

private theorem triangle_sound (gp : g.GeneralPosition 0) {s : Profile}
    {i : Player} (f : Bool) (hs : s i = 0) :
    Positive (coordinates g) (triangleRows s i f) := by
  have h1 : 1 ≠ s i := by rw [hs]; decide
  have h2 : 2 ≠ s i := by rw [hs]; decide
  have ht : 2 ≠ Function.update s i 1 i := by simp
  have hn : eval (coordinates g) (gain s i 1) ≠ 0 := by
    rcases lt_or_gt_of_ne (gp.payoffs s i 1 h1) with h | h
    · exact (gain_positive g h1 h).ne'
    · exact (gain_negative g h1 h).ne
  have hl : g.load (Function.update s i 1) 2 = g.load s 2 := by
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t
    by_cases he : t = i
    · simp [he, hs]
    · simp [Function.update_of_ne he]
  have he : eval (coordinates g) (gain s i 1) +
      eval (coordinates g) (gain (Function.update s i 1) i 2) =
      eval (coordinates g) (gain s i 2) := by
    rw [eval_gain _ _ _ _ h1, eval_gain _ _ _ _ ht, eval_gain _ _ _ _ h2,
      g.payoff_update s i 1 h1]
    unfold Game.deviationPayoff
    rw [hl]
    ring
  cases f <;> simp [Positive, triangleRows, opposite] <;>
    apply Classical.byContradiction <;> intro h <;> push_neg at h <;> apply hn <;> linarith

theorem basic {c : Codes 5} (ord : Ordered g c) (obs : Obstruction g 0 (rows c))
    (a : Shape) (ha : a.Valid c) : Positive (coordinates g) (a.comparisons c) := by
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
    obtain ⟨hs, hi⟩ := ha
    simpa [Positive, Shape.comparisons, mass_insert g j hi] using
      inclusion_increases_load (mass_pos g j hs) (g.weight_pos i j)
  | submodular j S i k =>
    obtain ⟨hs, hne, hi, hk⟩ := ha
    have hk' : k ∉ insert i S := by simp [hne.symm, hk]
    simpa [Positive, Shape.comparisons, mass_insert g j hk', mass_insert g j hi,
      mass_insert g j hk] using submodular_load (mass_pos g j hs)
        (g.weight_pos i j) (g.weight_pos k j)
  | singleton j S i k d =>
    obtain ⟨hs, hne, hi, hk⟩ := ha
    exact signs d (mass_pos g j hs) (g.weight_pos i j) (g.weight_pos k j)
      ((obs.general.weights j).ne hne) (eval_weight _ _ _) (eval_weight _ _ _)
      (by rw [eval_load, mass_insert g j hi]) (by rw [eval_load, mass_insert g j hk])
  | common j S T i d =>
    obtain ⟨hs, ht, hne, hi, hk⟩ := ha
    exact signs d (g.weight_pos i j) (mass_pos g j hs) (mass_pos g j ht)
      ((obs.general.sums j).ne hne) (eval_load _ _ _) (eval_load _ _ _)
      (by rw [eval_load, mass_insert g j hi, add_comm])
      (by rw [eval_load, mass_insert g j hk, add_comm])
  | ratio j k i a b d =>
    obtain ⟨hj, ha, hb⟩ := ha
    exact ratio_signs g obs.general d hj ha hb
  | profile s =>
    have h : ¬ ∀ i j, j ∈ rows c i → j ≠ s i →
        g.backgroundDeviationPayoff 0 s i j ≤ g.backgroundPayoff 0 s i :=
      fun he => obs.failure ⟨s, ha, he⟩
    push_neg at h
    obtain ⟨i, j, hj, hne, hbetter⟩ := h
    exact ⟨gain s i j, List.mem_map.mpr ⟨(i, j), mem_deviations.mpr ⟨hj, hne⟩, rfl⟩,
      gain_positive g hne hbetter⟩
  | arrow s t i k =>
    obtain ⟨hne, same, more, less⟩ := ha
    exact arrow_sound g obs.general hne same more less
  | triangle s i f => exact triangle_sound g obs.general f ha

end Ponds.Menus.FiveLog
