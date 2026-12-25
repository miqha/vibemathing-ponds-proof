import FourPlayersManyAtoms

/-! A checked bridge from numbered certificate clauses to the input conditions
of the four-player, four-resource argument. -/

namespace Ponds.FourPlayersSystem

open Certificates

instance InputShape.validDecidable (input : InputShape) : Decidable input.Valid := by
  cases input <;> unfold InputShape.Valid occupiedPrefix admissibleMove <;> infer_instance

def checkLiteral (form : ℕ → Form) (l : Lit) (a : AffineLit) : Bool :=
  (l.positive == !a.strict) && (List.finRange 60).all (fun j => form l.atom j == a.row j)

theorem checkLiteral_sound {form : ℕ → Form} {l : Lit} {a : AffineLit}
    (h : checkLiteral form l a = true) : matchesLiteral form l a := by
  rw [checkLiteral, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun j => beq_iff_eq.mp (h.2 j (by simp))⟩

/-- Check membership in both directions so the numbered clause has precisely
the source literals. Repeated occurrences of the same literal are harmless. -/
def checkInput (form : ℕ → Form) (input : InputShape) (clause : Clause) : Bool :=
  decide input.Valid &&
    (input.rows.all fun a => clause.any fun l => checkLiteral form l a) &&
    (clause.all fun l => input.rows.any fun a => checkLiteral form l a)

theorem checkInput_sound {x : LinearData} (h : NecessaryClauses x) {form : ℕ → Form}
    {input : InputShape} {clause : Clause} (checked : checkInput form input clause = true) :
    clause.Holds (fun id => evaluate x (form id) ≤ 0) := by
  simp only [checkInput, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true] at checked
  apply matched_input_holds h form input checked.1.1 clause
  intro a ha
  obtain ⟨l, hl, hcheck⟩ := checked.1.2 a ha
  exact ⟨l, hl, checkLiteral_sound hcheck⟩

end Ponds.FourPlayersSystem
