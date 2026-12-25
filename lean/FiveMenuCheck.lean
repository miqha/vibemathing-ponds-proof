import FiveMenuRestrictions
import MenuCheck
import Batteries.Tactic.OpenPrivate

/-!
Semantic check of nested conjunctions and strict disjunctions. The catalogue
only supplies proposed atoms and references. All signs, row coefficients,
subformula lists, menu conditions and backward edges are checked in Lean.
-/

namespace Ponds.Menus.FiveLog

open Certificates
open Log (lit)
open private align aligned from MenuCheck

inductive Atom where
  | linear (row : Row)
  | conjunction (terms : List ℕ)

inductive Input where
  | forward (id arg : ℕ)
  | backward (id : ℕ)
  | source (code : ℕ) (shape : Shape)
  | witness (id : ℕ) (r : Restriction)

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

def row (id : ℕ) : Row :=
  match db id with
  | .linear r => r
  | .conjunction _ => .basis 0

def valuation (x : Point) (id : ℕ) : Prop :=
  match db id with
  | .linear _ => (row db id).eval x ≤ 0
  | .conjunction args => ∀ a ∈ args,
      if _h : (lit a).atom < id then
        if (lit a).positive then valuation x (lit a).atom else ¬ valuation x (lit a).atom
      else False
termination_by id

theorem linear_value (x : Point) (id : ℕ) (h : linear db id = true) :
    valuation db x id ↔ (row db id).eval x ≤ 0 := by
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

/-- The expected row strictly positive makes the tested literal false.
This permits either a strict comparison or its weak sign-reversed form. -/
def rowMatch (r : Row) (l : Lit) : Bool :=
  linear db l.atom &&
    (if l.positive then r - row db l.atom else r + row db l.atom).pack.isZero

theorem row_sound {x : Point} {r : Row} {l : Lit}
    (h : rowMatch db r l = true) (hp : 0 < r.eval x) : ¬ l.Holds (valuation db x) := by
  obtain ⟨linearRow, ok⟩ := Bool.and_eq_true_iff.mp h
  have he := PackedRows.Row.eval_zero x ok
  rw [Lit.Holds, linear_value db x _ linearRow]
  split <;> rename_i hs
  · rw [if_pos hs, PackedRows.Row.eval_sub] at he
    linarith
  · rw [if_neg hs, PackedRows.Row.eval_add] at he
    exact not_not.mpr (by linarith)

def simple (rs : List Row) (l : Lit) : Bool :=
  if l.positive then valid db l.atom && align (rowMatch db) rs (terms db l.atom)
  else align (rowMatch db) rs [l]

theorem simple_sound {x : Point} {rs : List Row} {l : Lit}
    (h : simple db rs l = true) (hp : Positive x rs) : ¬ l.Holds (valuation db x) := by
  obtain ⟨r, hr, pos⟩ := hp
  unfold simple at h
  split at h
  · rename_i hs
    obtain ⟨good, matchRows⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨k, hk, ok⟩ := (aligned matchRows).1 r hr
    rw [Lit.Holds, if_pos hs]
    exact fun hv => row_sound db ok pos ((terms_value db x _ good).mp hv k hk)
  · obtain ⟨k, hk, ok⟩ := (aligned h).1 r hr
    rw [List.mem_singleton.mp hk] at ok
    exact row_sound db ok pos

private theorem of_not_neg {v : ℕ → Prop} {l : Lit} (h : ¬ l.neg.Holds v) : l.Holds v := by
  cases l with
  | mk a s => cases s <;> simp_all [Lit.neg, Lit.Holds]

def matchesBranch (b : List (List Row)) (id : ℕ) : Bool :=
  valid db id && align (fun rs l => simple db rs l.neg) b (terms db id)

theorem branch_sound {x : Point} {b : List (List Row)} {id : ℕ}
    (h : matchesBranch db b id = true) (hp : ∀ rs ∈ b, Positive x rs) : valuation db x id := by
  obtain ⟨good, matchB⟩ := Bool.and_eq_true_iff.mp h
  apply (terms_value db x _ good).mpr
  intro l hl
  obtain ⟨rs, hrs, ok⟩ := (aligned matchB).2 l hl
  exact of_not_neg (simple_sound db ok (hp rs hrs))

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

def read (c : Codes 5) : Input → Option Clause
  | .forward id arg =>
      if valid db id ∧ lit arg ∈ terms db id then some [⟨id, false⟩, lit arg] else none
  | .backward id =>
      if valid db id then some (⟨id, true⟩ :: (terms db id).map Lit.neg) else none
  | .source code a =>
      if a.Valid c ∧ simple db (a.comparisons c) (lit code).neg then some [lit code] else none
  | .witness id r =>
      if r.Valid (rows c) ∧ matchesAlternatives db (r.alternatives (rows c)) id then
        some [⟨id, false⟩] else none

theorem read_sound {x : Point} {c : Codes 5} (hx : Necessary c x) (input : Input) {cl : Clause}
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
    exact ⟨_, List.mem_singleton_self _, of_not_neg (simple_sound db ok.2 (hx.simple _ ok.1))⟩
  · rename_i ok
    cases h
    exact ⟨_, List.mem_singleton_self _, alternatives_sound db ok.2 (hx.restricted _ ok.1)⟩

def checkArithmetic := PackedRows.check (row db) (linear db)

theorem arithmetic_holds (x : Point) {c w} (h : checkArithmetic db c w = true) :
    c.Holds (valuation db x) :=
  arithmetic_sound (linear db) (fun i => (row db i).coeff) (valuation db x) x (linear_value db x)
    (PackedRows.check_sound (row db) h)

end Catalogue

def initialAt (db : Catalogue) (c : Codes 5) (part : ℕ → Array Input) (i : ℕ) : Option Clause :=
  (part (i / 32))[i % 32]?.bind (Catalogue.read db c)

theorem initial_sound {db : Catalogue} {c : Codes 5} {part : ℕ → Array Input}
    {x : Point} (hx : Necessary c x) (i : ℕ) (cl : Clause) (h : initialAt db c part i = some cl) :
    cl.Holds (Catalogue.valuation db x) := by
  unfold initialAt at h
  obtain ⟨input, _, hi⟩ := Option.bind_eq_some.mp h
  exact Catalogue.read_sound db hx input hi

end Ponds.Menus.FiveLog
