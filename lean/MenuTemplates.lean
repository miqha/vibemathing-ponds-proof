import MenuSymmetry

/-!
Sorting the four kinds of rows and covering the exact lists of menus in
negative1215/four.md and negative1215/five.md. Codes 0,1,2,3 stand for
ABC, AB, BC, AC, respectively. Absent-letter counts increase from A to C.
-/

namespace Ponds.Menus

open Finset

variable {n : ℕ}

abbrev Codes (n : ℕ) := Fin n → Fin 4

def row : Fin 4 → Finset (Fin 3) := ![univ, {0, 1}, {1, 2}, {0, 2}]

def first (t : Fin 4) : Fin 3 := if t = 2 then 1 else 0

def rows (c : Codes n) : Menu n := fun i => row (c i)

def absent (M : Menu n) (j : Fin 3) : ℕ := (univ.filter fun i => j ∉ M i).card

private def code (A : Finset (Fin 3)) : Fin 4 :=
  if A = univ then 0 else if 2 ∉ A then 1 else if 0 ∉ A then 2 else 3

private theorem decode : ∀ A : Finset (Fin 3), 2 ≤ A.card → row (code A) = A := by decide

private theorem absent_rename (M : Menu n) (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin 3))
    (j : Fin 3) : absent (Rename.menu p q M) j = absent M (q j) := by
  have he : (univ.filter fun i => j ∉ Rename.menu p q M i).map p.toEmbedding =
      univ.filter fun i => q j ∉ M i := by
    ext i
    simp only [mem_map_equiv, mem_filter, Rename.mem_menu, Equiv.apply_symm_apply, mem_univ]
  unfold absent
  rw [← he, card_map]

/-- These two tie-breakers are the strict signs used in the log-sum formulas. -/
structure Ordered (g : Game n 3) (c : Codes n) : Prop where
  rewards : ∀ j k, j < k → absent (rows c) j = absent (rows c) k → g.reward k < g.reward j
  weights : ∀ i k, i < k → c i = c k →
    g.weight k (first (c i)) < g.weight i (first (c i))

theorem sort_obstruction {g : Game n 3} {bg : Fin 3 → ℝ} {M : Menu n}
    (h : Obstruction g bg M) :
    ∃ (q : Equiv.Perm (Fin 3)) (g' : Game n 3) (c : Codes n),
      Obstruction g' (bg ∘ q) (rows c) ∧ (full (rows c)).card = (full M).card ∧
      Monotone c ∧ Monotone (absent (rows c)) ∧ Ordered g' c := by
  let resource (j) : ℕ ×ₗ ℝ := toLex (absent M j, -g.reward j)
  let q := Tuple.sort resource
  let t (i : Fin n) := code ((M i).map q.symm.toEmbedding)
  let player (i) : Fin 4 ×ₗ ℝ := toLex (t i, -g.weight i (q (first (t i))))
  let p := Tuple.sort player
  let c : Codes n := t ∘ p
  have he : rows c = Rename.menu p q M := by
    funext i
    exact decode ((M (p i)).map q.symm.toEmbedding) (by rw [card_map]; exact h.choices _)
  have miss (j) : absent (rows c) j = absent M (q j) := by rw [he, absent_rename]
  refine ⟨q, Rename.game p q g, c, he.symm ▸ Rename.obstruction p q g bg h,
    by rw [he, Rename.full_card], ?_, ?_, ?_, ?_⟩
  · intro i k hik
    exact Prod.Lex.monotone_fst _ _ (Tuple.monotone_sort player hik)
  · intro j k hjk
    rw [miss, miss]
    exact Prod.Lex.monotone_fst _ _ (Tuple.monotone_sort resource hjk)
  · intro j k hjk hmiss
    rw [miss, miss] at hmiss
    have le := Prod.Lex.toLex_le_toLex.mp (Tuple.monotone_sort resource hjk.le)
    exact lt_of_le_of_ne (neg_le_neg_iff.mp (le.resolve_left (not_lt_of_ge hmiss.ge)).2)
      (h.general.rewards.ne (q.injective.ne hjk.ne'))
  · intro i k hik same
    have le := Prod.Lex.toLex_le_toLex.mp (Tuple.monotone_sort player hik.le)
    have hw : -g.weight (p i) (q (first (c i))) ≤ -g.weight (p k) (q (first (c k))) :=
      (le.resolve_left (not_lt_of_ge same.ge)).2
    rw [← same] at hw
    exact lt_of_le_of_ne (neg_le_neg_iff.mp hw)
      ((h.general.weights _).ne (p.injective.ne hik.ne'))

/-- The order within each row matches the certificate names. -/
def fourTemplates : List (Codes 4) :=
  [![0,1,2,3], ![0,1,1,3], ![0,0,1,3], ![0,0,1,1], ![0,0,0,1], ![0,0,0,0]]

def fiveTemplates : List (Codes 5) :=
  [![0,1,1,2,3], ![0,1,1,3,3], ![0,1,1,1,3],
   ![0,0,1,2,3], ![0,0,1,1,3], ![0,0,1,1,1], ![0,0,0,1,1], ![0,0,0,1,3]]

def privateCase (n : ℕ) : Codes n := fun i => if i.val = 0 then 0 else 1

private def covered (ts : List (Codes n)) (limit : ℕ) (c : Codes n) : Prop :=
  0 < (full (rows c)).card → (full (rows c)).card ≤ limit →
  absent (rows c) 0 ≤ absent (rows c) 1 → absent (rows c) 1 ≤ absent (rows c) 2 →
  c = privateCase n ∨ c ∈ ts

private noncomputable instance (ts : List (Codes n)) (limit : ℕ) (c : Codes n) :
    Decidable (covered ts limit c) := by unfold covered; infer_instance

private theorem four_check : ∀ a b c d : Fin 4, a ≤ b → b ≤ c → c ≤ d →
    covered fourTemplates 4 ![a,b,c,d] := by decide +kernel

private theorem five_check : ∀ a b c d e : Fin 4, a ≤ b → b ≤ c → c ≤ d → d ≤ e →
    covered fiveTemplates 3 ![a,b,c,d,e] := by decide +kernel

def Cover (limit : ℕ) (ts : List (Codes n)) : Prop :=
  ∀ c : Codes n, Monotone c → Monotone (absent (rows c)) →
    (full (rows c)).Nonempty → (full (rows c)).card ≤ limit → c = privateCase n ∨ c ∈ ts

theorem four_cover : Cover 4 fourTemplates := by
  intro c hc ha hp hl
  have h := four_check (c 0) (c 1) (c 2) (c 3) (hc (by decide)) (hc (by decide)) (hc (by decide))
  have he : ![c 0,c 1,c 2,c 3] = c := by funext i; fin_cases i <;> rfl
  rw [he] at h
  exact h (card_pos.mpr hp) hl (ha (by decide)) (ha (by decide))

theorem five_cover : Cover 3 fiveTemplates := by
  intro c hc ha hp hl
  have h := five_check (c 0) (c 1) (c 2) (c 3) (c 4)
    (hc (by decide)) (hc (by decide)) (hc (by decide)) (hc (by decide))
  have he : ![c 0,c 1,c 2,c 3,c 4] = c := by funext i; fin_cases i <;> rfl
  rw [he] at h
  exact h (card_pos.mpr hp) hl (ha (by decide)) (ha (by decide))

end Ponds.Menus
