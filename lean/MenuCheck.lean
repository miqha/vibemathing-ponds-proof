import MenuRestrictions

/-!
Semantic check of nested conjunctions and strict disjunctions. The catalogue
only supplies proposed atoms and references. All signs, row coefficients,
subformula lists, menu conditions and backward edges are checked in Lean.
-/

namespace Ponds.Menus.Log

open Certificates

inductive Atom where
  | linear (row : List (Fin 63 × ℤ))
  | conjunction (terms : List ℕ)

inductive Input where
  | forward (id arg : ℕ)
  | backward (id : ℕ)
  | source (id : ℕ) (shape : Shape)
  | witness (id : ℕ) (r : Restriction)

def lit (code : ℕ) : Lit := ⟨code / 2, code % 2 == 0⟩

abbrev Catalogue := ℕ → Atom

namespace Catalogue

variable (db : Catalogue)

def terms (id : ℕ) : Clause :=
  match db id with
  | .linear _ => [⟨id, true⟩]
  | .conjunction args => args.map lit

def valid (id : ℕ) : Bool :=
  match db id with
  | .linear _ => true
  | .conjunction args => args.all fun a => decide ((lit a).atom < id)

def linear (id : ℕ) : Bool :=
  match db id with
  | .linear _ => true
  | _ => false

def entries (id : ℕ) : List (Fin 63 × ℤ) :=
  match db id with
  | .linear row => row
  | _ => []

def form (id : ℕ) (k : Fin 63) : ℤ :=
  match (entries db id).find? (fun p => p.1 == k) with
  | none => 0
  | some p => p.2

def support (id : ℕ) := (entries db id).map Prod.fst

private theorem form_zero (id : ℕ) (k : Fin 63) (h : k ∉ support db id) : form db id k = 0 := by
  unfold form
  cases hfind : (entries db id).find? (fun p => p.1 == k) with
  | none => rfl
  | some p =>
    have heq : p.1 = k := by simpa using List.find?_some hfind
    exact (h (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hfind, heq⟩)).elim

def valuation (x : Point) (id : ℕ) : Prop :=
  match db id with
  | .linear _ => WeightedRow.evaluate (form db id) x ≤ 0
  | .conjunction args => ∀ a ∈ args,
      if _h : (lit a).atom < id then
        if (lit a).positive then valuation x (lit a).atom else ¬ valuation x (lit a).atom
      else False
termination_by id

theorem linear_value (x : Point) (id : ℕ) (h : linear db id = true) :
    valuation db x id ↔ WeightedRow.evaluate (form db id) x ≤ 0 := by
  rw [valuation]
  cases he : db id <;> simp [linear, he] at h ⊢

theorem terms_value (x : Point) (id : ℕ) (h : valid db id = true) :
    valuation db x id ↔ ∀ a ∈ terms db id, a.Holds (valuation db x) := by
  cases he : db id with
  | linear _ => simp [terms, he, Lit.Holds]
  | conjunction args =>
    simp only [valid, he, List.all_eq_true, decide_eq_true_eq] at h
    rw [valuation, he]
    simp only [terms, he, List.forall_mem_map]
    exact forall_congr' fun a => forall_congr' fun ha => by rw [dif_pos (h a ha)]; rfl

/-- An ordered alignment is checked, so matching a large disjunction takes
one pass through its candidate witnesses. -/
private def align {α β} (rel : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => rel a b && align rel as bs
  | _, _ => false

private theorem aligned {α β} {rel : α → β → Bool} {as : List α} {bs : List β}
    (h : align rel as bs = true) :
    (∀ a ∈ as, ∃ b ∈ bs, rel a b = true) ∧ (∀ b ∈ bs, ∃ a ∈ as, rel a b = true) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [align] at h ⊢
  | cons a as ih =>
    cases bs with
    | nil => simp [align] at h
    | cons b bs =>
      obtain ⟨hab, rest⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨left, right⟩ := ih rest
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, by simp, hab⟩
        obtain ⟨y, hy, hv⟩ := left x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, hv⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, by simp, hab⟩
        obtain ⟨x, hx, hv⟩ := right y hy
        exact ⟨x, List.mem_cons_of_mem _ hx, hv⟩

def rowMatch (r : Row) (l : Lit) : Bool :=
  l.positive && linear db l.atom &&
    (r.support ++ support db l.atom).all fun k => form db l.atom k == r.coeff k

theorem row_sound {x : Point} {r : Row} {l : Lit}
    (h : rowMatch db r l = true) (hp : 0 < eval x r) : ¬ l.Holds (valuation db x) := by
  simp only [rowMatch, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have he : form db l.atom = r.coeff := by
    funext k
    by_cases hm : k ∈ r.support ++ support db l.atom
    · exact h.2 k hm
    simp only [List.mem_append, not_or] at hm
    rw [form_zero db _ _ hm.2, r.coeff_zero k hm.1]
  rw [Lit.Holds, if_pos h.1.1, linear_value db x _ h.1.2, he]
  exact not_le_of_gt hp

def simple (rs : List Row) (id : ℕ) : Bool :=
  valid db id && align (rowMatch db) rs (terms db id)

theorem simple_sound {x : Point} {rs : List Row} {id : ℕ}
    (h : simple db rs id = true) (hp : Positive x rs) : ¬ valuation db x id := by
  obtain ⟨good, matchRows⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨r, hr, pos⟩ := hp
  obtain ⟨l, hl, ok⟩ := (aligned matchRows).1 r hr
  exact fun hv => row_sound db ok pos ((terms_value db x _ good).mp hv l hl)

def matchesBranch (b : List (List Row)) (id : ℕ) : Bool :=
  valid db id && align (fun rs l => !l.positive && simple db rs l.atom) b (terms db id)

theorem branch_sound {x : Point} {b : List (List Row)} {id : ℕ}
    (h : matchesBranch db b id = true) (hp : ∀ rs ∈ b, Positive x rs) : valuation db x id := by
  obtain ⟨good, matchB⟩ := Bool.and_eq_true_iff.mp h
  apply (terms_value db x _ good).mpr
  intro l hl
  obtain ⟨rs, hrs, ok⟩ := (aligned matchB).2 l hl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  simpa only [Lit.Holds, ok.1, Bool.false_eq_true, if_false] using
    simple_sound db ok.2 (hp rs hrs)

def matchesAlternatives (alts : List (List (List Row))) (id : ℕ) : Bool :=
  valid db id && align (fun b l => !l.positive && matchesBranch db b l.atom) alts (terms db id)

theorem alternatives_sound {x : Point} {alts : List (List (List Row))} {id : ℕ}
    (h : matchesAlternatives db alts id = true) (hp : Feasible x alts) : ¬ valuation db x id := by
  obtain ⟨good, matchA⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨b, hb, pos⟩ := hp
  obtain ⟨l, hl, ok⟩ := (aligned matchA).1 b hb
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  intro hv
  have hn := (terms_value db x _ good).mp hv l hl
  simp only [Lit.Holds, ok.1, Bool.false_eq_true, if_false] at hn
  exact hn (branch_sound db ok.2 pos)

def read (c : Codes 4) : Input → Option Clause
  | .forward id arg =>
      if valid db id ∧ lit arg ∈ terms db id then some [⟨id, false⟩, lit arg] else none
  | .backward id =>
      if valid db id then some (⟨id, true⟩ :: (terms db id).map Lit.neg) else none
  | .source id a =>
      if a.Valid c ∧ simple db (a.comparisons c) id then some [⟨id, false⟩] else none
  | .witness id r =>
      if r.Valid (rows c) ∧ matchesAlternatives db (r.alternatives (rows c)) id then
        some [⟨id, false⟩] else none

theorem read_sound {x : Point} {c : Codes 4} (hx : Necessary c x) (input : Input) {cl : Clause}
    (h : read db c input = some cl) : cl.Holds (valuation db x) := by
  cases input <;> simp only [read] at h <;> split at h <;> try contradiction
  · rename_i id arg ok
    cases h
    by_cases hv : valuation db x id
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        (terms_value db x _ ok.1).mp hv _ ok.2⟩
    · exact ⟨_, List.mem_cons_self, hv⟩
  · rename_i id ok
    cases h
    by_cases hv : valuation db x id
    · exact ⟨_, List.mem_cons_self, hv⟩
    rw [terms_value db x _ ok] at hv
    push_neg at hv
    obtain ⟨l, hl, hn⟩ := hv
    refine ⟨l.neg, List.mem_cons_of_mem _ (List.mem_map_of_mem hl), ?_⟩
    cases l with
    | mk a s => cases s <;> simp [Lit.Holds, Lit.neg] at hn ⊢ <;> exact hn
  · rename_i ok
    cases h
    exact ⟨_, List.mem_singleton_self _, simple_sound db ok.2 (hx.simple _ ok.1)⟩
  · rename_i ok
    cases h
    exact ⟨_, List.mem_singleton_self _, alternatives_sound db ok.2 (hx.restricted _ ok.1)⟩

def checkArithmetic := sparseArithmeticCheck (linear db) (form db) (support db)

theorem arithmetic_holds (x : Point) {c w} (h : checkArithmetic db c w = true) :
    c.Holds (valuation db x) :=
  arithmetic_sound (linear db) (form db) (valuation db x) x (linear_value db x)
    (arithmeticCheck_of_sparse (form_zero db) h)

end Catalogue

def initialAt (db : Catalogue) (c : Codes 4) (part : ℕ → Array Input) (i : ℕ) : Option Clause :=
  (part (i / 32))[i % 32]?.bind (Catalogue.read db c)

theorem initial_sound {db : Catalogue} {c : Codes 4} {part : ℕ → Array Input}
    {x : Point} (hx : Necessary c x) (i : ℕ) (cl : Clause) (h : initialAt db c part i = some cl) :
    cl.Holds (Catalogue.valuation db x) := by
  unfold initialAt at h
  obtain ⟨input, _, hi⟩ := Option.bind_eq_some.mp h
  exact Catalogue.read_sound db hx input hi

def stepAt (part : ℕ → Array (List ℕ × List ℕ)) (i : ℕ) : Option TraceStep :=
  (part (i / 32))[i % 32]?.map fun (codes, weights) =>
    .arithmetic (codes.map lit) weights

end Ponds.Menus.Log
