import Certificates
import FourPlayersManySystem
import FourPlayersThreeAtoms

/-! Affine rows for the four-by-four clause vocabulary in `direct.py`.
Coordinate zero denotes the constant 1, coordinates 1–3 are `t0`–`t2`, and
the remaining coordinates hold the four columns at masks 2–15. -/

namespace Ponds.FourPlayersSystem

open Certificates FourPlayersLog
open scoped BigOperators

abbrev Player := Fin 4
abbrev Resource := Fin 4
abbrev Profile := Player → Resource
abbrev Mask := FourPlayersThree.Mask
abbrev decodeMask := FourPlayersThree.decodeMask
abbrev encodeMask := FourPlayersThree.encodeMask
abbrev Form := Fin 60 → ℤ

def loadIndex (j : Resource) (m : Mask) : Fin 60 :=
  ⟨4 + 14 * j.val + (m.val - 2), by omega⟩

def coordinates (x : LinearData) (c : Fin 60) : ℝ :=
  if c.val = 0 then 1 else if h : c.val < 4 then
    x.p ⟨c.val - 1, by omega⟩
  else x.Y ⟨(c.val - 4) / 14, by omega⟩ (decodeMask ⟨(c.val - 4) % 14 + 2, by omega⟩)

@[simp] theorem coordinates_zero (x : LinearData) : coordinates x 0 = 1 := by
  simp [coordinates]

private theorem coordinates_loadIndex (x : LinearData) (j : Resource) (m : Mask)
    (hm : 2 ≤ m.val) : coordinates x (loadIndex j m) = x.Y j (decodeMask m) := by
  have hdiv : (4 + 14 * j.val + (m.val - 2) - 4) / 14 = j.val := by omega
  have hmod : (4 + 14 * j.val + (m.val - 2) - 4) % 14 + 2 = m.val := by omega
  have h0 : 4 + 14 * j.val + (m.val - 2) ≠ 0 := by omega
  have h4 : ¬ 4 + 14 * j.val + (m.val - 2) < 4 := by omega
  simp [coordinates, loadIndex, h0, h4, hdiv, hmod]

def basis (c : Fin 60) : Form := fun d => if d = c then 1 else 0

def constRow : Form := basis 0

def rewardRow (j : Resource) : Form :=
  if j = 3 then 0 else basis ⟨j.val + 1, by omega⟩

def loadRow (j : Resource) (m : Mask) : Form :=
  if m.val < 2 then 0 else basis (loadIndex j m)

def coalitionRow (j : Resource) (S : Finset Player) : Form := loadRow j (encodeMask S)

def evaluate (x : LinearData) (a : Form) : ℝ := WeightedRow.evaluate a (coordinates x)

@[simp] theorem evaluate_zero (x : LinearData) : evaluate x 0 = 0 := by
  simp [evaluate, WeightedRow.evaluate]

@[simp] theorem evaluate_add (x : LinearData) (a b : Form) :
    evaluate x (a + b) = evaluate x a + evaluate x b := by
  simp [evaluate, WeightedRow.evaluate, add_mul, Finset.sum_add_distrib]

@[simp] theorem evaluate_sub (x : LinearData) (a b : Form) :
    evaluate x (a - b) = evaluate x a - evaluate x b := by
  simp [evaluate, WeightedRow.evaluate, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem evaluate_zsmul (x : LinearData) (a : Form) (c : ℤ) :
    evaluate x (c • a) = (c : ℝ) * evaluate x a := by
  simp [evaluate, WeightedRow.evaluate, zsmul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem evaluate_basis (x : LinearData) (c : Fin 60) :
    evaluate x (basis c) = coordinates x c := by
  classical
  simp [evaluate, WeightedRow.evaluate, basis, ite_mul]

@[simp] theorem evaluate_constRow (x : LinearData) : evaluate x constRow = 1 := by
  rw [constRow, evaluate_basis, coordinates_zero]

theorem evaluate_rewardRow {x : LinearData} (h : NecessaryClauses x) (j : Resource) :
    evaluate x (rewardRow j) = x.p j := by
  by_cases hj : j = 3
  · subst j
    simp [rewardRow, h.rewardZero]
  · have hne : j.val ≠ 3 := fun he => hj (Fin.ext he)
    have hlt : j.val + 1 < 4 := by omega
    rw [rewardRow, if_neg hj, evaluate_basis]
    simp [coordinates, hlt]

theorem evaluate_loadRow {x : LinearData} (h : NecessaryClauses x) (j : Resource) (m : Mask)
    (hm : m ≠ 0) : evaluate x (loadRow j m) = x.Y j (decodeMask m) := by
  by_cases h1 : m = 1
  · subst m
    have hdecode : decodeMask 1 = {0} := by decide
    simp [loadRow, hdecode, h.firstWeightZero]
  · have hm' : 2 ≤ m.val := by
      have h0' : m.val ≠ 0 := fun h0 => hm (Fin.ext h0)
      have h1' : m.val ≠ 1 := fun hv => h1 (Fin.ext hv)
      omega
    rw [loadRow, if_neg (by omega), evaluate_basis, coordinates_loadIndex x j m hm']

theorem evaluate_coalitionRow {x : LinearData} (h : NecessaryClauses x) (j : Resource)
    (S : Finset Player) (hS : S.Nonempty) : evaluate x (coalitionRow j S) = x.Y j S := by
  have hm : encodeMask S ≠ 0 := by
    intro he
    have hdecode : decodeMask 0 = ∅ := by decide
    have hempty := FourPlayersThree.decode_encode S
    change decodeMask (encodeMask S) = S at hempty
    rw [he, hdecode] at hempty
    simp [← hempty] at hS
  rw [coalitionRow, evaluate_loadRow h j (encodeMask S) hm]
  exact congrArg (x.Y j) (FourPlayersThree.decode_encode S)

def moveRow (s : Profile) (i : Player) (k : Resource) : Form :=
  rewardRow k + coalitionRow k {i} + coalitionRow (s i) (users s (s i)) - rewardRow (s i)
    - coalitionRow (s i) {i} - coalitionRow k (insert i (users s k))

theorem evaluate_moveRow {x : LinearData} (h : NecessaryClauses x)
    (s : Profile) (i : Player) (k : Resource) : evaluate x (moveRow s i k) = moveValue x s i k := by
  have hi : i ∈ users s (s i) := by simp [users]
  simp only [moveRow, moveValue, evaluate_add, evaluate_sub, evaluate_rewardRow h,
    evaluate_coalitionRow h _ {i} ⟨i, by simp⟩,
    evaluate_coalitionRow h (s i) (users s (s i)) ⟨i, hi⟩,
    evaluate_coalitionRow h k (insert i (users s k)) ⟨i, by simp⟩]

theorem moveRow_of_empty (s : Profile) (i : Player) (k : Resource) (hk : users s k = ∅) :
    moveRow s i k = rewardRow k + coalitionRow (s i) (users s (s i)) - rewardRow (s i)
      - coalitionRow (s i) {i} := by
  simp only [moveRow, hk, Finset.insert_empty]
  ring

structure AffineLit where
  row : Form
  strict : Bool

def AffineLit.Holds (x : LinearData) (a : AffineLit) : Prop :=
  if a.strict then 0 < evaluate x a.row else evaluate x a.row ≤ 0

abbrev AffineClause := List AffineLit

def AffineClause.Holds (x : LinearData) : AffineClause → Prop
  | [] => False
  | a :: rest => a.Holds x ∨ AffineClause.Holds x rest

theorem affine_holds_iff (x : LinearData) (c : AffineClause) :
    c.Holds x ↔ ∃ a ∈ c, AffineLit.Holds x a := by
  induction c with
  | nil => simp [AffineClause.Holds]
  | cons a rest ih => simp [AffineClause.Holds, ih, List.mem_cons, or_and_right, exists_or]

inductive DifferenceClause where
  | positiveToPositive
  | positiveIsShallow
  | nonpositiveToNonpositive
  | nonpositiveIsShallow

/-- Source clause shape before literal numbering and set serialization. -/
inductive InputShape where
  | reward (a : Fin 3)
  | firstColumn (a : Fin 3)
  | pairLower (j : Resource) (i k : Player)
  | pairUpper (j : Resource) (i k : Player)
  | inclusion (j : Resource) (i : Player) (S : Finset Player)
  | submodular (j : Resource) (i k : Player) (S : Finset Player)
  | difference (kind : DifferenceClause) (j : Resource) (i k : Player) (S : Finset Player)
  | profile (s : Profile) (moves : List (Player × Resource))

def InputShape.Valid : InputShape → Prop
  | .reward _ | .firstColumn _ => True
  | .pairLower _ i k | .pairUpper _ i k => i < k
  | .inclusion _ i S => S.Nonempty ∧ i ∉ S
  | .submodular _ i k S | .difference _ _ i k S => i < k ∧ S.Nonempty ∧ i ∉ S ∧ k ∉ S
  | .profile s moves => occupiedPrefix s ∧ ∀ i k, (i, k) ∈ moves ↔ admissibleMove s i k

private def strict (a : Form) : AffineLit := ⟨a, true⟩
private def weak (a : Form) : AffineLit := ⟨a, false⟩

def InputShape.rows : InputShape → AffineClause
  | .reward a => [strict (rewardRow a.castSucc - rewardRow a.succ)]
  | .firstColumn a => [strict (coalitionRow 0 {a.castSucc} - coalitionRow 0 {a.succ})]
  | .pairLower j i k => [strict ((2 : ℤ) • coalitionRow j {i, k} - coalitionRow j {i}
      - coalitionRow j {k} - (2 : ℤ) • constRow)]
  | .pairUpper j i k => [strict (coalitionRow j {i} + constRow - coalitionRow j {i, k}),
      strict (coalitionRow j {k} + constRow - coalitionRow j {i, k})]
  | .inclusion j i S => [strict (coalitionRow j (insert i S) - coalitionRow j S)]
  | .submodular j i k S => [strict (coalitionRow j (insert i S) + coalitionRow j (insert k S)
      - coalitionRow j S - coalitionRow j (insert k (insert i S)))]
  | .difference kind j i k S =>
      let a := coalitionRow j {i} - coalitionRow j {k}
      let b := coalitionRow j (insert i S) - coalitionRow j (insert k S)
      let d := a - b
      match kind with
      | .positiveToPositive => [weak a, strict b]
      | .positiveIsShallow => [weak b, strict d]
      | .nonpositiveToNonpositive => [strict a, weak b]
      | .nonpositiveIsShallow => [strict b, weak d]
  | .profile s moves => moves.map fun (i, k) => strict (moveRow s i k)

theorem InputShape.sound {x : LinearData} (h : NecessaryClauses x)
    (c : InputShape) (hc : c.Valid) : c.rows.Holds x := by
  classical
  cases c with
  | reward a =>
      simpa [rows, AffineClause.Holds, AffineLit.Holds, strict, evaluate_rewardRow h, sub_pos] using
        h.strictRewards a
  | firstColumn a =>
      simpa [rows, AffineClause.Holds, AffineLit.Holds, strict,
        evaluate_coalitionRow h 0 {a.castSucc} (Finset.singleton_nonempty _),
        evaluate_coalitionRow h 0 {a.succ} (Finset.singleton_nonempty _), sub_pos] using h.strictFirstColumn a
  | pairLower j i k =>
      have hpair := (h.pairs j i k (show i < k from hc)).1
      simp only [rows, AffineClause.Holds, AffineLit.Holds, strict, ↓reduceIte, or_false,
        evaluate_sub, evaluate_zsmul, evaluate_constRow,
        evaluate_coalitionRow h j {i} ⟨i, by simp⟩,
        evaluate_coalitionRow h j {k} ⟨k, by simp⟩,
        evaluate_coalitionRow h j {i, k} ⟨i, by simp⟩]
      norm_num
      linarith
  | pairUpper j i k =>
      have hpair := (h.pairs j i k (show i < k from hc)).2
      simp [rows, AffineClause.Holds, AffineLit.Holds, strict,
        evaluate_coalitionRow h j {i} ⟨i, by simp⟩,
        evaluate_coalitionRow h j {k} ⟨k, by simp⟩,
        evaluate_coalitionRow h j {i, k} ⟨i, by simp⟩]
      rcases hpair with hi | hk
      · left; linarith
      · right; linarith
  | inclusion j i S =>
      obtain ⟨hS, hi⟩ := hc
      simpa [rows, AffineClause.Holds, AffineLit.Holds, strict, sub_pos,
        evaluate_coalitionRow h j S hS,
        evaluate_coalitionRow h j (insert i S) ⟨i, by simp⟩] using h.inclusion j i S hS hi
  | submodular j i k S =>
      obtain ⟨hik, hS, hi, hk⟩ := hc
      have hsub := h.submodularity j i k S hik hS hi hk
      simp [rows, AffineClause.Holds, AffineLit.Holds, strict,
        evaluate_coalitionRow h j S hS,
        evaluate_coalitionRow h j (insert i S) ⟨i, by simp⟩,
        evaluate_coalitionRow h j (insert k S) ⟨k, by simp⟩,
        evaluate_coalitionRow h j (insert k (insert i S)) ⟨k, by simp⟩]
      linarith
  | difference kind j i k S =>
      obtain ⟨hik, hS, hi, hk⟩ := hc
      obtain ⟨h1, h2, h3, h4⟩ := h.differences j i k S hik hS hi hk
      have ha := evaluate_coalitionRow h j {i} ⟨i, by simp⟩
      have hb := evaluate_coalitionRow h j {k} ⟨k, by simp⟩
      have hai := evaluate_coalitionRow h j (insert i S) ⟨i, by simp⟩
      have hbk := evaluate_coalitionRow h j (insert k S) ⟨k, by simp⟩
      cases kind <;> simp only [rows, AffineClause.Holds, AffineLit.Holds, strict, weak,
        evaluate_sub, ha, hb, hai, hbk, ↓reduceIte, or_false]
      · by_cases hp : 0 < x.Y j {i} - x.Y j {k}
        · exact Or.inr (h1 hp)
        · exact Or.inl (le_of_not_gt hp)
      · by_cases hp : 0 < x.Y j (insert i S) - x.Y j (insert k S)
        · exact Or.inr (sub_pos.mpr (h2 hp))
        · exact Or.inl (le_of_not_gt hp)
      · by_cases hp : 0 < x.Y j {i} - x.Y j {k}
        · exact Or.inl hp
        · exact Or.inr (h3 (le_of_not_gt hp))
      · by_cases hp : 0 < x.Y j (insert i S) - x.Y j (insert k S)
        · exact Or.inl hp
        · exact Or.inr (sub_nonpos.mpr (h4 (le_of_not_gt hp)))
  | profile s moves =>
      obtain ⟨i, k, hm, hp⟩ := h.profiles s hc.1
      apply (affine_holds_iff x _).mpr
      refine ⟨strict (moveRow s i k), List.mem_map.mpr ⟨(i, k), (hc.2 i k).mpr hm, rfl⟩, ?_⟩
      simpa [AffineLit.Holds, strict, evaluate_moveRow h] using hp

/-- The replay treats a true atom as `row ≤ 0`, so strict source literals are negative atoms. -/
def matchesLiteral (form : ℕ → Form) (l : Lit) (a : AffineLit) : Prop :=
  l.positive = !a.strict ∧ ∀ j, form l.atom j = a.row j

theorem matched_input_holds {x : LinearData} (h : NecessaryClauses x) (form : ℕ → Form)
    (input : InputShape) (hi : input.Valid) (c : Clause)
    (hm : ∀ a ∈ input.rows, ∃ l ∈ c, matchesLiteral form l a) :
    c.Holds (fun id => evaluate x (form id) ≤ 0) := by
  obtain ⟨a, ha, ht⟩ := (affine_holds_iff x _).mp (input.sound h hi)
  obtain ⟨l, hl, hsign, hrow⟩ := hm a ha
  refine ⟨l, hl, ?_⟩
  have hr : form l.atom = a.row := funext hrow
  cases hs : a.strict <;> simpa [Lit.Holds, AffineLit.Holds, hr, hsign, hs, not_le] using ht

end Ponds.FourPlayersSystem
