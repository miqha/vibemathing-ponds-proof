import FivePlayersThreeCertData

/-! Interpretation of all three kinds of input and arithmetic in the direct trace. -/

namespace Ponds.FivePlayers.ThreeCertificate

open Certificates

def atom (id : ℕ) : Atom := (atomPart (id / 32))[id % 32]?.getD .constantTrue

def terms (id : ℕ) : List ℕ :=
  match atom id with
  | .constantTrue => []
  | .linear _ => [id]
  | .conjunction ids => ids

def linear (id : ℕ) : Bool :=
  match atom id with
  | .linear _ => true
  | _ => false

def entries (id : ℕ) : List (Fin 36 × ℤ) :=
  match atom id with
  | .linear row => row
  | _ => []

def form (id : ℕ) : Row := fun k =>
  match (entries id).find? (fun p => p.1 == k) with
  | none => 0
  | some p => p.2

def support (id : ℕ) := (entries id).map Prod.fst

private theorem form_zero (id : ℕ) (k : Fin 36) (h : k ∉ support id) : form id k = 0 := by
  unfold form
  cases hfind : (entries id).find? (fun p => p.1 == k) with
  | none => rfl
  | some p =>
    have heq : p.1 = k := by simpa using List.find?_some hfind
    exact (h (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hfind, heq⟩)).elim

def valuation (x : Point) (id : ℕ) : Prop :=
  ∀ a ∈ terms id, WeightedRow.evaluate (form a) x ≤ 0

private theorem linear_value (x : Point) (id : ℕ) (h : linear id = true) :
    valuation x id ↔ WeightedRow.evaluate (form id) x ≤ 0 := by
  cases he : atom id <;> simp [valuation, terms, linear, he] at h ⊢

def matchesRow (r : Row) (a : ℕ) : Bool :=
  (List.finRange 36).all fun k => form a k == r k

/-- Each returned clause has a semantic proof independent of the order of the
catalogue. An invalid witness fails the initial lookup. -/
def Input.read : Input → Option Clause
  | .forward id a =>
      if a ∈ terms id ∧ linear a = true then some [⟨id, false⟩, ⟨a, true⟩] else none
  | .backward id =>
      if (terms id).all linear then
        some (⟨id, true⟩ :: (terms id).map fun a => ⟨a, false⟩)
      else none
  | .source id shape =>
      if shape.Valid ∧ (shape.rows.all fun r => (terms id).any (matchesRow r)) = true then
        some [⟨id, false⟩]
      else none

theorem Input.sound {x : Point} (hx : Necessary x) (input : Input) {c : Clause}
    (h : input.read = some c) : c.Holds (valuation x) := by
  cases input with
  | forward id a =>
    simp only [Input.read] at h
    split at h
    · rename_i hgood
      cases h
      by_cases hid : valuation x id
      · exact ⟨⟨a, true⟩, by simp, (linear_value x a hgood.2).mpr (hid a hgood.1)⟩
      · exact ⟨⟨id, false⟩, by simp, hid⟩
    · contradiction
  | backward id =>
    simp only [Input.read] at h
    split at h
    · rename_i hgood
      cases h
      by_cases hid : valuation x id
      · exact ⟨⟨id, true⟩, by simp, hid⟩
      · unfold valuation at hid
        push_neg at hid
        obtain ⟨a, ha, hp⟩ := hid
        have hlin := linear_value x a (List.all_eq_true.mp hgood a ha)
        refine ⟨⟨a, false⟩, List.mem_cons_of_mem _ (List.mem_map_of_mem ha), ?_⟩
        exact fun hv => not_le_of_gt hp (hlin.mp hv)
    · contradiction
  | source id shape =>
    simp only [Input.read] at h
    split at h
    · rename_i hgood
      cases h
      obtain ⟨r, hr, hp⟩ := hx shape hgood.1
      obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hgood.2 r hr)
      have he : form a = r := funext fun k =>
        beq_iff_eq.mp (List.all_eq_true.mp heq k (by simp))
      refine ⟨⟨id, false⟩, by simp, ?_⟩
      change ¬ valuation x id
      intro hv
      exact not_le_of_gt hp (by simpa only [he] using hv a ha)
    · contradiction

def initialAt (i : ℕ) : Option Clause :=
  (inputPart (i / 32))[i % 32]?.bind Input.read

theorem initial_sound {x : Point} (hx : Necessary x) (i : ℕ) (c : Clause)
    (h : initialAt i = some c) : c.Holds (valuation x) := by
  unfold initialAt at h
  obtain ⟨input, _, hi⟩ := Option.bind_eq_some.mp h
  exact Input.sound hx input hi

def stepAt (i : ℕ) : Option TraceStep :=
  (tracePart (i / 32))[i % 32]?.map fun (codes, weights) =>
    .arithmetic (codes.map fun n => ⟨n / 2, n % 2 == 0⟩) weights

def checkArithmetic := sparseArithmeticCheck linear form support

theorem arithmetic_holds (x : Point) {c w} (h : checkArithmetic c w = true) :
    c.Holds (valuation x) :=
  arithmetic_sound linear form (valuation x) x (linear_value x)
    (arithmeticCheck_of_sparse form_zero h)

end Ponds.FivePlayers.ThreeCertificate
