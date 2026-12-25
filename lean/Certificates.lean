import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Soundness lemmas for the arithmetic and unit propagation steps
used by the finite exclusions in the project's three equilibrium proofs. -/

namespace Ponds.Certificates

open scoped BigOperators

structure WeightedRow (d : ℕ) where
  row : Fin d → ℤ
  weight : ℕ
  strict : Bool

namespace WeightedRow

variable {d : ℕ}

def evaluate (a : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (a j : ℝ) * x j

def Satisfied (a : WeightedRow d) (x : Fin d → ℝ) : Prop :=
  if a.strict then 0 < evaluate a.row x else 0 ≤ evaluate a.row x

def combine (rows : List (WeightedRow d)) (j : Fin d) : ℤ :=
  match rows with
  | [] => 0
  | a :: rest => (a.weight : ℤ) * a.row j + combine rest j

def total (rows : List (WeightedRow d)) (x : Fin d → ℝ) : ℝ :=
  match rows with
  | [] => 0
  | a :: rest => (a.weight : ℝ) * evaluate a.row x + total rest x

theorem evaluate_combine (rows : List (WeightedRow d)) (x : Fin d → ℝ) :
    evaluate (combine rows) x = total rows x := by
  induction rows with
  | nil => simp [evaluate, combine, total]
  | cons a rest ih =>
    simp only [evaluate, combine, total, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      add_mul, Finset.sum_add_distrib]
    simp only [evaluate] at ih
    rw [ih, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem evaluate_nonneg {a : WeightedRow d} {x : Fin d → ℝ}
    (h : a.Satisfied x) : 0 ≤ evaluate a.row x := by
  by_cases hs : a.strict = true
  · exact (show 0 < evaluate a.row x by simpa [Satisfied, hs] using h).le
  · simpa [Satisfied, hs] using h

theorem total_nonneg {rows : List (WeightedRow d)} {x : Fin d → ℝ}
    (h : ∀ a ∈ rows, a.Satisfied x) : 0 ≤ total rows x := by
  induction rows with
  | nil => norm_num [total]
  | cons a rest ih =>
    exact add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (evaluate_nonneg (h a (by simp))))
      (ih fun b hb => h b (by simp [hb]))

theorem total_pos {rows : List (WeightedRow d)} {x : Fin d → ℝ}
    (h : ∀ a ∈ rows, a.Satisfied x)
    (hstrict : ∃ a ∈ rows, a.strict = true ∧ 0 < a.weight) : 0 < total rows x := by
  induction rows with
  | nil => simp at hstrict
  | cons a rest ih =>
    have hrest : ∀ b ∈ rest, b.Satisfied x := fun b hb => h b (by simp [hb])
    have ha := h a (by simp)
    rcases hstrict with ⟨b, hb, hs, hw⟩
    rcases List.mem_cons.mp hb with heq | hb
    · subst b
      have hrow : 0 < evaluate a.row x := by simpa [Satisfied, hs] using ha
      exact add_pos_of_pos_of_nonneg
        (mul_pos (by exact_mod_cast hw) hrow) (total_nonneg hrest)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (Nat.cast_nonneg _) (evaluate_nonneg ha))
        (ih hrest ⟨b, hb, hs, hw⟩)

/-- The homogeneous Farkas step: a cancelled sum with a positively weighted
strict row cannot have all its premises satisfied over the reals. -/
theorem impossible {rows : List (WeightedRow d)}
    (hcancel : ∀ j, combine rows j = 0)
    (hstrict : ∃ a ∈ rows, a.strict = true ∧ 0 < a.weight)
    (x : Fin d → ℝ) : ¬ (∀ a ∈ rows, a.Satisfied x) := by
  intro h
  have hp := total_pos h hstrict
  rw [← evaluate_combine] at hp
  simp [evaluate, hcancel] at hp

end WeightedRow

structure Lit where
  atom : ℕ
  positive : Bool
  deriving DecidableEq

namespace Lit

def neg (a : Lit) : Lit := ⟨a.atom, !a.positive⟩

def Holds (valuation : ℕ → Prop) (a : Lit) : Prop :=
  if a.positive then valuation a.atom else ¬valuation a.atom

theorem not_holds_neg {valuation : ℕ → Prop} {a : Lit}
    (h : a.Holds valuation) : ¬ (a.neg.Holds valuation) := by
  cases a with
  | mk atom polarity => cases polarity <;> simp_all [Holds, neg]

end Lit

abbrev Clause := List Lit

def Clause.Holds (valuation : ℕ → Prop) (clause : Clause) : Prop :=
  ∃ l ∈ clause, l.Holds valuation

def remaining (falseLits clause : Clause) : Clause :=
  clause.filter fun l => !falseLits.contains l

/-- A hint is valid if it finishes in conflict or keeps exactly one unassigned
literal. The inputs have no erasure step, matching the reduced RUP trace. -/
def rup (falseLits : Clause) (hints : List Clause) : Bool :=
  match hints with
  | [] => false
  | clause :: rest =>
    match remaining falseLits clause with
    | [] => true
    | [unit] => rup (unit.neg :: falseLits) rest
    | _ => false

private theorem literal_mem_remaining {valuation : ℕ → Prop} {falseLits clause : Clause}
    (hf : ∀ l ∈ falseLits, ¬ l.Holds valuation)
    {l : Lit} (hl : l ∈ clause) (ht : l.Holds valuation) :
    l ∈ remaining falseLits clause := by
  have hnot : l ∉ falseLits := fun hmem => hf l hmem ht
  simpa [remaining, List.mem_filter, hnot] using hl

private theorem rup_conflict {valuation : ℕ → Prop} (hints : List Clause)
    (falseLits : Clause) (hq : rup falseLits hints = true)
    (hf : ∀ l ∈ falseLits, ¬ l.Holds valuation)
    (hc : ∀ clause ∈ hints, clause.Holds valuation) : False := by
  induction hints generalizing falseLits with
  | nil => simp [rup] at hq
  | cons clause rest ih =>
    obtain ⟨l, hl, ht⟩ := hc clause (by simp)
    have hmem := literal_mem_remaining hf hl ht
    cases hrem : remaining falseLits clause with
    | nil => simp [hrem] at hmem
    | cons unit tail =>
      cases tail with
      | nil =>
        have heq : l = unit := by simpa [hrem] using hmem
        subst l
        exact ih (unit.neg :: falseLits) (by simpa [rup, hrem] using hq)
          (by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact Lit.not_holds_neg ht
            · exact hf a ha)
          (fun c hm => hc c (by simp [hm]))
      | cons a as => simp [rup, hrem] at hq

/-- The clausal inference used in the certificates: if falsifying a proposed
clause yields a conflict, the proposed clause follows from the hinted clauses. -/
theorem rup_sound {valuation : ℕ → Prop} {clause : Clause} {hints : List Clause}
    (h : rup clause hints = true) (hc : ∀ c ∈ hints, c.Holds valuation) :
    clause.Holds valuation := by
  classical
  by_contra hn
  exact rup_conflict hints clause h
    (fun l hl ht => hn ⟨l, hl, ht⟩) hc

section Trace

variable {d : ℕ}

def makeRow (form : ℕ → Fin d → ℤ) (lit : Lit) (weight : ℕ) : WeightedRow d :=
  ⟨fun j => if lit.positive then form lit.atom j else -form lit.atom j, weight, lit.positive⟩

def certificateRows (form : ℕ → Fin d → ℤ) (clause : Clause) (weights : List ℕ) :
    List (WeightedRow d) :=
  (clause.zip weights).map fun (lit, weight) => makeRow form lit weight

def arithmeticCheck (arithmetic : ℕ → Bool) (form : ℕ → Fin d → ℤ)
    (clause : Clause) (weights : List ℕ) : Bool :=
  let rows := certificateRows form clause weights
  (clause.all fun lit => arithmetic lit.atom) &&
    ((List.finRange d).all fun j => WeightedRow.combine rows j == 0) &&
    (rows.any fun row => row.strict && row.weight != 0)

private theorem evaluate_neg (a : Fin d → ℤ) (x : Fin d → ℝ) :
    WeightedRow.evaluate (fun j => -a j) x = -WeightedRow.evaluate a x := by
  simp [WeightedRow.evaluate, Finset.sum_neg_distrib]

theorem arithmetic_sound (arithmetic : ℕ → Bool) (form : ℕ → Fin d → ℤ)
    (valuation : ℕ → Prop) (x : Fin d → ℝ)
    (hval : ∀ a, arithmetic a = true →
      (valuation a ↔ WeightedRow.evaluate (form a) x ≤ 0))
    {clause : Clause} {weights : List ℕ}
    (h : arithmeticCheck arithmetic form clause weights = true) :
    clause.Holds valuation := by
  classical
  simp only [arithmeticCheck, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, List.any_eq_true, bne_iff_ne] at h
  obtain ⟨⟨harith, hcancel⟩, hstrict⟩ := h
  by_contra hn
  apply WeightedRow.impossible
    (fun j => hcancel j (by simp))
    (hstrict.imp fun row ⟨hm, hs, hw⟩ => ⟨hm, hs, Nat.pos_of_ne_zero hw⟩) x
  intro row hmem
  simp only [certificateRows, List.mem_map] at hmem
  obtain ⟨⟨lit, weight⟩, hzip, rfl⟩ := hmem
  have hclause : lit ∈ clause := List.of_mem_zip hzip |>.1
  have hf : ¬ lit.Holds valuation := fun ht => hn ⟨lit, hclause, ht⟩
  have he := hval lit.atom (harith lit hclause)
  cases lit with
  | mk atom polarity =>
    cases polarity with
    | false =>
      simpa [Lit.Holds, makeRow, WeightedRow.Satisfied, evaluate_neg, ← he] using hf
    | true =>
      simpa [Lit.Holds, makeRow, WeightedRow.Satisfied, he, not_le] using hf

inductive TraceStep where
  | arithmetic (clause : Clause) (weights : List ℕ)
  | logical (clause : Clause) (hints : List ℕ)

def TraceStep.clause : TraceStep → Clause
  | .arithmetic clause _ => clause
  | .logical clause _ => clause

def hintClauses (db : Array Clause) : List ℕ → Option (List Clause)
  | [] => some []
  | i :: is => do
    let clause ← db[i]?
    let rest ← hintClauses db is
    pure (clause :: rest)

private theorem mem_db_of_mem_hints {db : Array Clause} {ids : List ℕ}
    {hints : List Clause} (h : hintClauses db ids = some hints) :
    ∀ c ∈ hints, c ∈ db := by
  induction ids generalizing hints with
  | nil => simp_all [hintClauses]
  | cons i is ih =>
    cases hi : db[i]? with
    | none => simp [hintClauses, hi] at h
    | some c =>
      cases hr : hintClauses db is with
      | none => simp [hintClauses, hi, hr] at h
      | some rest =>
        have he : c :: rest = hints := by simpa [hintClauses, hi, hr] using h
        subst hints
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Array.mem_of_getElem? hi
        · exact ih hr a ha

def checkStep (arithmetic : ℕ → Bool) (form : ℕ → Fin d → ℤ)
    (db : Array Clause) (step : TraceStep) : Bool :=
  match step with
  | .arithmetic clause weights => arithmeticCheck arithmetic form clause weights
  | .logical clause hints =>
    match hintClauses db hints with
    | none => false
    | some clauses => rup clause clauses

theorem step_sound (arithmetic : ℕ → Bool) (form : ℕ → Fin d → ℤ)
    (valuation : ℕ → Prop) (x : Fin d → ℝ)
    (hval : ∀ a, arithmetic a = true →
      (valuation a ↔ WeightedRow.evaluate (form a) x ≤ 0))
    {db : Array Clause} (hdb : ∀ c ∈ db, c.Holds valuation)
    {step : TraceStep} (h : checkStep arithmetic form db step = true) :
    step.clause.Holds valuation := by
  cases step with
  | arithmetic clause weights => exact arithmetic_sound arithmetic form valuation x hval h
  | logical clause ids =>
    cases hs : hintClauses db ids with
    | none => simp [checkStep, hs] at h
    | some hints =>
      exact rup_sound (by simpa [checkStep, hs] using h)
        (fun c hc => hdb c (mem_db_of_mem_hints hs c hc))

def runTrace (arithmetic : ℕ → Bool) (form : ℕ → Fin d → ℤ) :
    Array Clause → List TraceStep → Option (Array Clause)
  | db, [] => some db
  | db, step :: steps =>
    if checkStep arithmetic form db step then
      runTrace arithmetic form (db.push step.clause) steps
    else none

theorem trace_sound (arithmetic : ℕ → Bool) (form : ℕ → Fin d → ℤ)
    (valuation : ℕ → Prop) (x : Fin d → ℝ)
    (hval : ∀ a, arithmetic a = true →
      (valuation a ↔ WeightedRow.evaluate (form a) x ≤ 0))
    {db result : Array Clause} (hdb : ∀ c ∈ db, c.Holds valuation)
    {steps : List TraceStep} (hr : runTrace arithmetic form db steps = some result) :
    ∀ c ∈ result, c.Holds valuation := by
  induction steps generalizing db with
  | nil =>
    have heq : db = result := by simpa [runTrace] using hr
    subst result
    exact hdb
  | cons step steps ih =>
    by_cases h : checkStep arithmetic form db step = true
    · have hstep := step_sound arithmetic form valuation x hval hdb h
      have hnext : ∀ c ∈ db.push step.clause, c.Holds valuation := by
        intro c hc
        rcases Array.mem_push.mp hc with hm | rfl
        · exact hdb c hm
        · exact hstep
      exact ih hnext (by simpa [runTrace, h] using hr)
    · simp [runTrace, h] at hr

def refutationCheck (arithmetic : ℕ → Bool) (form : ℕ → Fin d → ℤ)
    (db : Array Clause) (steps : List TraceStep) : Bool :=
  match runTrace arithmetic form db steps with
  | none => false
  | some result =>
    match result.back? with
    | some [] => true
    | _ => false

theorem refutation_sound (arithmetic : ℕ → Bool) (form : ℕ → Fin d → ℤ)
    (valuation : ℕ → Prop) (x : Fin d → ℝ)
    (hval : ∀ a, arithmetic a = true →
      (valuation a ↔ WeightedRow.evaluate (form a) x ≤ 0))
    {db : Array Clause} {steps : List TraceStep}
    (h : refutationCheck arithmetic form db steps = true) :
    ¬ (∀ c ∈ db, c.Holds valuation) := by
  intro hdb
  cases hrun : runTrace arithmetic form db steps with
  | none => simp [refutationCheck, hrun] at h
  | some result =>
    cases hback : result.back? with
    | none => simp [refutationCheck, hrun, hback] at h
    | some clause =>
      cases clause with
      | nil =>
        have hm : [] ∈ result := Array.mem_of_getElem? (by simpa [Array.back?] using hback)
        have hfalse := trace_sound arithmetic form valuation x hval hdb hrun [] hm
        simp [Clause.Holds] at hfalse
      | cons lit rest => simp [refutationCheck, hrun, hback] at h

/-- Check only positions occurring in the sparse arithmetic rows. -/
def sparseArithmeticCheck (arithmetic : ℕ → Bool) (form : ℕ → Fin d → ℤ)
    (support : ℕ → List (Fin d)) (clause : Clause) (weights : List ℕ) : Bool :=
  let rows := certificateRows form clause weights
  (clause.all fun lit => arithmetic lit.atom) &&
    ((clause.flatMap fun lit => support lit.atom).all
      fun j => WeightedRow.combine rows j == 0) &&
    (rows.any fun row => row.strict && row.weight != 0)

private theorem combined_zero_of_rows {rows : List (WeightedRow d)} {j : Fin d}
    (h : ∀ a ∈ rows, a.row j = 0) : WeightedRow.combine rows j = 0 := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    simp [WeightedRow.combine, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem arithmeticCheck_of_sparse {arithmetic : ℕ → Bool} {form : ℕ → Fin d → ℤ}
    {support : ℕ → List (Fin d)} (hform : ∀ id j, j ∉ support id → form id j = 0)
    {clause : Clause} {weights : List ℕ}
    (h : sparseArithmeticCheck arithmetic form support clause weights = true) :
    arithmeticCheck arithmetic form clause weights = true := by
  simp only [arithmeticCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    sparseArithmeticCheck] at *
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  intro j _
  by_cases hj : j ∈ clause.flatMap (fun lit => support lit.atom)
  · exact h.1.2 j hj
  · apply combined_zero_of_rows
    intro row hrow
    obtain ⟨⟨lit, weight⟩, hz, rfl⟩ := List.mem_map.mp hrow
    have hl := (List.of_mem_zip hz).1
    have hzero := hform lit.atom j (fun hm => hj (List.mem_flatMap.mpr ⟨lit, hl, hm⟩))
    simp [makeRow, hzero]

/-- For kernel reduction, a trace can be checked in independent blocks. Each
logical hint must refer to an initial clause or a strictly earlier step. -/
def earlierClause (initial : ℕ → Option Clause) (initialCount : ℕ)
    (steps : ℕ → Option TraceStep) (index ref : ℕ) : Option Clause :=
  if ref < initialCount then initial ref
  else
    let previous := ref - initialCount
    if previous < index then (steps previous).map TraceStep.clause else none

def checkIndexedStep (checkArithmetic : Clause → List ℕ → Bool)
    (initial : ℕ → Option Clause) (initialCount : ℕ) (steps : ℕ → Option TraceStep)
    (index : ℕ) : Bool :=
  match steps index with
  | none => false
  | some (.arithmetic clause weights) => checkArithmetic clause weights
  | some (.logical clause ids) =>
    match ids.mapM (earlierClause initial initialCount steps index) with
    | none => false
    | some hints => rup clause hints

private theorem from_mapM {f : ℕ → Option Clause} {ids : List ℕ} {hints : List Clause}
    (h : ids.mapM f = some hints) :
    ∀ c ∈ hints, ∃ i ∈ ids, f i = some c := by
  induction ids generalizing hints with
  | nil => simp_all
  | cons i rest ih =>
    cases hi : f i with
    | none => simp [List.mapM_cons, hi] at h
    | some c =>
      cases hr : rest.mapM f with
      | none => simp [List.mapM_cons, hi, hr] at h
      | some tail =>
        have he : c :: tail = hints := by simpa [List.mapM_cons, hi, hr] using h
        subst hints
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨i, by simp, hi⟩
        · obtain ⟨k, hk, hval⟩ := ih hr a ha
          exact ⟨k, by simp [hk], hval⟩

theorem indexed_trace_sound (checkArithmetic : Clause → List ℕ → Bool)
    (valuation : ℕ → Prop)
    (harith : ∀ {clause weights}, checkArithmetic clause weights = true → clause.Holds valuation)
    {initial : ℕ → Option Clause} {initialCount : ℕ}
    (hinit : ∀ i c, i < initialCount → initial i = some c → c.Holds valuation)
    {steps : ℕ → Option TraceStep} {count : ℕ}
    (hchecks : ∀ i < count, checkIndexedStep checkArithmetic initial initialCount steps i = true)
    (index : ℕ) (hindex : index < count) {step : TraceStep}
    (hstep : steps index = some step) :
    step.clause.Holds valuation := by
  induction index using Nat.strong_induction_on generalizing step with
  | h index ih =>
    have hchecked := hchecks index hindex
    cases step with
    | arithmetic clause weights =>
      exact harith (by simpa [checkIndexedStep, hstep] using hchecked)
    | logical clause ids =>
      cases hhints : ids.mapM (earlierClause initial initialCount steps index) with
      | none => simp [checkIndexedStep, hstep, hhints] at hchecked
      | some hints =>
        apply rup_sound (by simpa [checkIndexedStep, hstep, hhints] using hchecked)
        intro c hc
        obtain ⟨ref, _, href⟩ := from_mapM hhints c hc
        by_cases hin : ref < initialCount
        · exact hinit ref c hin (by simpa [earlierClause, hin] using href)
        · by_cases hprior : ref - initialCount < index
          · cases hprev : steps (ref - initialCount) with
            | none => simp [earlierClause, hin, hprior, hprev] at href
            | some prev =>
              have he : prev.clause = c := by simpa [earlierClause, hin, hprior, hprev] using href
              rw [← he]
              exact ih _ hprior (hprior.trans hindex) hprev
          · simp [earlierClause, hin, hprior] at href

end Trace
end Ponds.Certificates
