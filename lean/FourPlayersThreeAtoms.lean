import FourPlayersThree
import Certificates

/-!
# Linear atoms of the four-player certificate

The coordinate numbers here match `experiments/easy4_1221/check.py`.
Coordinates 0 and 1 are the log prizes of A and B. The log load on resource
`j` at a nonempty coalition uses coordinate `16*j + mask`, with singleton
mask 1 represented by a zero row. The unused coordinates are harmless.
-/

namespace Ponds.FourPlayersThree

open Ponds.Certificates

abbrev Mask := Fin 16
abbrev Form := Fin 48 → ℤ

def decodeMask (mask : Mask) : Finset Player :=
  Finset.univ.filter fun i => mask.val.testBit i.val

def encodeMask (S : Finset Player) : Mask :=
  ⟨(if (0 : Player) ∈ S then 1 else 0) + (if (1 : Player) ∈ S then 2 else 0) +
    (if (2 : Player) ∈ S then 4 else 0) + (if (3 : Player) ∈ S then 8 else 0), by
      split <;> split <;> split <;> split <;> decide⟩

theorem decode_encode (S : Finset Player) : decodeMask (encodeMask S) = S := by
  ext i
  fin_cases i <;>
    by_cases h0 : (0 : Player) ∈ S <;> by_cases h1 : (1 : Player) ∈ S <;>
    by_cases h2 : (2 : Player) ∈ S <;> by_cases h3 : (3 : Player) ∈ S <;>
    simp [decodeMask, encodeMask, h0, h1, h2, h3] <;> decide

def maskIndex (j : Resource) (m : Mask) : Fin 48 :=
  ⟨16 * j.val + m.val, by omega⟩

noncomputable def coordinates (p : Resource → ℝ)
    (Y : Resource → Finset Player → ℝ) (index : Fin 48) : ℝ :=
  if index = 0 then p 0 else if index = 1 then p 1 else
    Y ⟨index.val / 16, by omega⟩ (decodeMask ⟨index.val % 16, by omega⟩)

private theorem coordinates_maskIndex (p : Resource → ℝ)
    (Y : Resource → Finset Player → ℝ) (j : Resource) (m : Mask)
    (h0 : m ≠ 0) (h1 : m ≠ 1) :
    coordinates p Y (maskIndex j m) = Y j (decodeMask m) := by
  have h0' : m.val ≠ 0 := fun h => h0 (Fin.ext h)
  have h1' : m.val ≠ 1 := fun h => h1 (Fin.ext h)
  have hindex0 : maskIndex j m ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    change 16 * j.val + m.val = 0 at this
    omega
  have hindex1 : maskIndex j m ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    change 16 * j.val + m.val = 1 at this
    omega
  have hdiv : (16 * j.val + m.val) / 16 = j.val := by omega
  have hmod : (16 * j.val + m.val) % 16 = m.val := by omega
  rw [coordinates, if_neg hindex0, if_neg hindex1]
  simp [maskIndex, hdiv, hmod]

def basis (index : Fin 48) : Form := fun k => if k = index then 1 else 0

def rewardRow (j : Resource) : Form :=
  if j = 0 then basis 0 else if j = 1 then basis 1 else 0

def loadRow (j : Resource) (m : Mask) : Form :=
  if m = 1 then 0 else basis (maskIndex j m)

def coalitionRow (j : Resource) (S : Finset Player) : Form :=
  loadRow j (encodeMask S)

def scoreRow (s : Profile) (i : Player) (j : Resource) : Form :=
  rewardRow j + coalitionRow j {i} - coalitionRow j (insert i (occupants s j))

noncomputable def evaluate (a : Form) (p : Resource → ℝ)
    (Y : Resource → Finset Player → ℝ) : ℝ :=
  WeightedRow.evaluate a (coordinates p Y)

private theorem evaluate_zero (p : Resource → ℝ) (Y : Resource → Finset Player → ℝ) :
    evaluate 0 p Y = 0 := by simp [evaluate, WeightedRow.evaluate]

theorem evaluate_add (a b : Form) (p : Resource → ℝ) (Y : Resource → Finset Player → ℝ) :
    evaluate (a + b) p Y = evaluate a p Y + evaluate b p Y := by
  simp [evaluate, WeightedRow.evaluate, add_mul, Finset.sum_add_distrib]

theorem evaluate_sub (a b : Form) (p : Resource → ℝ) (Y : Resource → Finset Player → ℝ) :
    evaluate (a - b) p Y = evaluate a p Y - evaluate b p Y := by
  simp [evaluate, WeightedRow.evaluate, sub_mul, Finset.sum_sub_distrib]

private theorem evaluate_basis (index : Fin 48) (p : Resource → ℝ)
    (Y : Resource → Finset Player → ℝ) :
    evaluate (basis index) p Y = coordinates p Y index := by
  classical
  simp [evaluate, WeightedRow.evaluate, basis, ite_mul]

theorem evaluate_rewardRow {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) (j : Resource) : evaluate (rewardRow j) p Y = p j := by
  fin_cases j <;> simp [rewardRow, evaluate_basis, evaluate_zero, coordinates, h.reward_zero]

theorem evaluate_loadRow {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) (j : Resource) (m : Mask) (hm : m ≠ 0) :
    evaluate (loadRow j m) p Y = Y j (decodeMask m) := by
  by_cases h1 : m = 1
  · subst m
    have hdecode : decodeMask 1 = {0} := by decide
    simp [loadRow, evaluate_zero, hdecode, h.load_zero]
  · rw [loadRow, if_neg h1, evaluate_basis, coordinates_maskIndex p Y j m hm h1]

theorem evaluate_coalitionRow {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) (j : Resource) (S : Finset Player) (hS : S.Nonempty) :
    evaluate (coalitionRow j S) p Y = Y j S := by
  have hm : encodeMask S ≠ 0 := by
    intro he
    have hdecode : decodeMask 0 = ∅ := by decide
    have hempty := decode_encode S
    rw [he, hdecode] at hempty
    simp [← hempty] at hS
  rw [coalitionRow, evaluate_loadRow h j (encodeMask S) hm, decode_encode]

theorem evaluate_scoreRow {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) (s : Profile) (i : Player) (j : Resource) :
    evaluate (scoreRow s i j) p Y = score p Y s i j := by
  rw [scoreRow, evaluate_sub, evaluate_add, evaluate_rewardRow h,
    evaluate_coalitionRow h j {i} ⟨i, by simp⟩,
    evaluate_coalitionRow h j (insert i (occupants s j)) ⟨i, by simp⟩]
  rfl

/-- Every catalogue move comparison is strict exactly when the corresponding
non-strict arithmetic atom is false. -/
theorem strictScore_iff_atom_false {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) (s : Profile) (i : Player) (j : Resource) :
    score p Y s i (s i) < score p Y s i j ↔
      ¬ evaluate (scoreRow s i j - scoreRow s i (s i)) p Y ≤ 0 := by
  rw [evaluate_sub, evaluate_scoreRow h, evaluate_scoreRow h]
  simp only [not_le, sub_pos]

/-- The positive literal for the solver atom comparing two linear forms. -/
def linearLE (p : Resource → ℝ) (Y : Resource → Finset Player → ℝ)
    (a b : Form) : Prop :=
  evaluate (a - b) p Y ≤ 0

theorem initial_rewards {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) :
    linearLE p Y (rewardRow 2) (rewardRow 1) ∧ linearLE p Y (rewardRow 1) (rewardRow 0) := by
  simpa only [linearLE, evaluate_sub, evaluate_rewardRow h, sub_nonpos] using h.reward_order

theorem initial_weights {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) (i k : Player) (hik : i < k) :
    linearLE p Y 0 (coalitionRow 0 {i} - coalitionRow 0 {k}) := by
  rw [linearLE, evaluate_sub, evaluate_zero, evaluate_sub,
    evaluate_coalitionRow h 0 {i} ⟨i, by simp⟩,
    evaluate_coalitionRow h 0 {k} ⟨k, by simp⟩]
  linarith only [h.weight_order i k hik]

theorem initial_growth {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) (j : Resource) (S : Finset Player) (i : Player)
    (hS : S.Nonempty) (hi : i ∉ S) :
    ¬ linearLE p Y (coalitionRow j (insert i S)) (coalitionRow j S) := by
  rw [linearLE, evaluate_sub, evaluate_coalitionRow h j (insert i S) ⟨i, by simp⟩,
    evaluate_coalitionRow h j S hS, not_le, sub_pos]
  exact h.growth j S i hS hi

theorem initial_contraction {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) (j : Resource) (S : Finset Player) (i k : Player)
    (hS : S.Nonempty) (hik : i < k) (hi : i ∉ S) (hk : k ∉ S) :
    let x := coalitionRow j {i} - coalitionRow j {k}
    let z := coalitionRow j (insert i S) - coalitionRow j (insert k S)
    (linearLE p Y z x ∧ linearLE p Y 0 z) ∨ (linearLE p Y x z ∧ linearLE p Y z 0) := by
  have hr := h.contraction j S i k hS hik hi hk
  simp only [linearLE, evaluate_sub, evaluate_zero, sub_nonpos,
    evaluate_coalitionRow h j {i} ⟨i, by simp⟩,
    evaluate_coalitionRow h j {k} ⟨k, by simp⟩,
    evaluate_coalitionRow h j (insert i S) ⟨i, by simp⟩,
    evaluate_coalitionRow h j (insert k S) ⟨k, by simp⟩]
  rcases hr with ⟨hz, hzx⟩ | ⟨hxz, hz⟩
  · exact Or.inl ⟨hzx, hz⟩
  · exact Or.inr ⟨hxz, sub_nonpos.mp hz⟩

theorem initial_profile {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) (s : Profile) :
    ∃ i j, j ≠ s i ∧ ¬ linearLE p Y (scoreRow s i j) (scoreRow s i (s i)) := by
  obtain ⟨i, j, hne, hlt⟩ := h.no_nash s
  exact ⟨i, j, hne, (strictScore_iff_atom_false h s i j).mp hlt⟩

end Ponds.FourPlayersThree
