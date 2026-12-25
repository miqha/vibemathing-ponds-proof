import Certificates

/-! Affine arithmetic steps used by the four-by-four trace. The chosen
coordinate has value one, and every other coefficient must cancel. -/

namespace Ponds.Certificates

open scoped BigOperators

variable {d : ℕ}

def affineArithmeticCheck (constant : Fin d) (arithmetic : ℕ → Bool)
    (form : ℕ → Fin d → ℤ) (support : ℕ → List (Fin d))
    (clause : Clause) (weights : List ℕ) : Bool :=
  let rows := certificateRows form clause weights
  let c := WeightedRow.combine rows constant
  (clause.all fun lit => arithmetic lit.atom) &&
    ((clause.flatMap fun lit => support lit.atom).all
      fun j => j == constant || WeightedRow.combine rows j == 0) &&
    (decide (c < 0) || (c == 0 && rows.any fun row => row.strict && row.weight != 0))

private theorem combine_eq_zero {rows : List (WeightedRow d)} {j : Fin d}
    (h : ∀ a ∈ rows, a.row j = 0) : WeightedRow.combine rows j = 0 := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    simp [WeightedRow.combine, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem weighted_total_eq_constant (rows : List (WeightedRow d)) (x : Fin d → ℝ)
    (constant : Fin d) (hx : x constant = 1)
    (hcancel : ∀ j, j ≠ constant → WeightedRow.combine rows j = 0) :
    WeightedRow.total rows x = (WeightedRow.combine rows constant : ℝ) := by
  rw [← WeightedRow.evaluate_combine]
  unfold WeightedRow.evaluate
  rw [Finset.sum_eq_single constant, hx, mul_one]
  · intro j _ hj
    simp [hcancel j hj]
  · simp

theorem affine_arithmetic_sound (constant : Fin d) (arithmetic : ℕ → Bool)
    (form : ℕ → Fin d → ℤ) (support : ℕ → List (Fin d))
    (hform : ∀ id j, j ∉ support id → form id j = 0)
    (valuation : ℕ → Prop) (x : Fin d → ℝ) (hx : x constant = 1)
    (hval : ∀ a, arithmetic a = true →
      (valuation a ↔ WeightedRow.evaluate (form a) x ≤ 0))
    {clause : Clause} {weights : List ℕ}
    (h : affineArithmeticCheck constant arithmetic form support clause weights = true) :
    clause.Holds valuation := by
  classical
  by_contra hn
  simp only [affineArithmeticCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq, List.any_eq_true, bne_iff_ne] at h
  obtain ⟨⟨harith, hcancel⟩, hsign⟩ := h
  let rows := certificateRows form clause weights
  have hcancels (j : Fin d) (hj : j ≠ constant) : WeightedRow.combine rows j = 0 := by
    by_cases hm : j ∈ clause.flatMap (fun lit => support lit.atom)
    · exact (hcancel j hm).resolve_left hj
    · apply combine_eq_zero
      intro row hrow
      obtain ⟨⟨lit, weight⟩, hz, rfl⟩ := List.mem_map.mp hrow
      have hl := (List.of_mem_zip hz).1
      have hzero := hform lit.atom j (fun hl' => hm (List.mem_flatMap.mpr ⟨lit, hl, hl'⟩))
      simp [makeRow, hzero]
  have hrows : ∀ row ∈ rows, row.Satisfied x := by
    intro row hmem
    obtain ⟨⟨lit, weight⟩, hzip, rfl⟩ := List.mem_map.mp hmem
    have hclause : lit ∈ clause := (List.of_mem_zip hzip).1
    have hf : ¬ lit.Holds valuation := fun ht => hn ⟨lit, hclause, ht⟩
    have he := hval lit.atom (harith lit hclause)
    cases lit with
    | mk atom polarity =>
      cases polarity with
      | false =>
        have hv : valuation atom := by simpa [Lit.Holds] using hf
        have hle := he.mp hv
        simpa [makeRow, WeightedRow.Satisfied, WeightedRow.evaluate,
          Finset.sum_neg_distrib] using hle
      | true =>
        simpa [Lit.Holds, makeRow, WeightedRow.Satisfied, he, not_le] using hf
  have htotal := weighted_total_eq_constant rows x constant hx hcancels
  rcases hsign with hnegative | ⟨hzero, hstrict⟩
  · have hnegative' : WeightedRow.total rows x < 0 := by
      rw [htotal]
      exact_mod_cast hnegative
    exact (not_lt_of_ge (WeightedRow.total_nonneg hrows)) hnegative'
  · have hpositive := WeightedRow.total_pos hrows
      (hstrict.imp fun row ⟨hm, hs, hw⟩ => ⟨hm, hs, Nat.pos_of_ne_zero hw⟩)
    rw [htotal, hzero, Int.cast_zero] at hpositive
    exact (lt_irrefl 0) hpositive

end Ponds.Certificates
