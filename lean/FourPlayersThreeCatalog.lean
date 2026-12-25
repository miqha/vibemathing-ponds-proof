import FourPlayersThreeAtoms
import FourPlayersThreeCatalogData

/-!
# Interpretation of the certificate catalogue

Arithmetic atoms denote non-strict inequalities. A truth atom and two levels
of auxiliary conjunctions encode the initial conditions as clauses.
-/

namespace Ponds.FourPlayersThree

open Ponds.Certificates

def baseValuation (p : Resource → ℝ) (Y : Resource → Finset Player → ℝ)
    (id : ℕ) : Prop :=
  if arithmeticAtom id then evaluate (atomForm id) p Y ≤ 0 else id = 1

def extendValuation (p : Resource → ℝ) (Y : Resource → Finset Player → ℝ)
    (lower : ℕ → Prop) (id : ℕ) : Prop :=
  if arithmeticAtom id then evaluate (atomForm id) p Y ≤ 0 else
    id = 1 ∨ ∀ l ∈ auxiliaryArgs id, l.Holds lower

def certificateValuation (p : Resource → ℝ) (Y : Resource → Finset Player → ℝ) : ℕ → Prop :=
  extendValuation p Y (extendValuation p Y (baseValuation p Y))

theorem certificateValuation_arithmetic (p : Resource → ℝ)
    (Y : Resource → Finset Player → ℝ) {id : ℕ} (h : arithmeticAtom id = true) :
    certificateValuation p Y id ↔ evaluate (atomForm id) p Y ≤ 0 := by
  simp [certificateValuation, extendValuation, h]

theorem certificateValuation_linearLE (p : Resource → ℝ)
    (Y : Resource → Finset Player → ℝ) {id : ℕ} (h : arithmeticAtom id = true)
    (a b : Form) (hrow : ∀ k, atomForm id k = (a - b) k) :
    certificateValuation p Y id ↔ linearLE p Y a b := by
  rw [certificateValuation_arithmetic p Y h, linearLE, funext hrow]

private theorem valueArithmetic_same (p : Resource → ℝ) (Y : Resource → Finset Player → ℝ)
    (read : ℕ → Prop) {l : Lit} (h : arithmeticAtom l.atom = true) :
    l.Holds (extendValuation p Y read) ↔ l.Holds (baseValuation p Y) := by
  simp [Lit.Holds, extendValuation, baseValuation, h]

private theorem evalLit_extend_once_iff_twice (p : Resource → ℝ)
    (Y : Resource → Finset Player → ℝ) (l : Lit)
    (h : ∀ k ∈ auxiliaryArgs l.atom, arithmeticAtom k.atom = true) :
    l.Holds (extendValuation p Y (baseValuation p Y)) ↔ l.Holds (certificateValuation p Y) := by
  have hv : extendValuation p Y (baseValuation p Y) l.atom ↔ certificateValuation p Y l.atom := by
    unfold certificateValuation extendValuation
    split
    · rfl
    · constructor <;> intro ha <;> rcases ha with hn | ha
      · exact Or.inl hn
      · exact Or.inr fun k hk =>
          (valueArithmetic_same p Y (baseValuation p Y) (h k hk)).mpr (ha k hk)
      · exact Or.inl hn
      · exact Or.inr fun k hk =>
          (valueArithmetic_same p Y (baseValuation p Y) (h k hk)).mp (ha k hk)
  simp [Lit.Holds, hv]

/-- Every catalogue conjunction can be read using the common valuation if its
arguments are arithmetic atoms or conjunctions of arithmetic atoms. -/
theorem certificateValuation_aux (p : Resource → ℝ) (Y : Resource → Finset Player → ℝ)
    {id : ℕ} (haux : arithmeticAtom id = false) (hnot : id ≠ 1)
    (hdepth : ∀ l ∈ auxiliaryArgs id, ∀ k ∈ auxiliaryArgs l.atom, arithmeticAtom k.atom = true) :
    certificateValuation p Y id ↔ ∀ l ∈ auxiliaryArgs id, l.Holds (certificateValuation p Y) := by
  have heq : certificateValuation p Y id ↔
      ∀ l ∈ auxiliaryArgs id, l.Holds (extendValuation p Y (baseValuation p Y)) := by
    change (if arithmeticAtom id then evaluate (atomForm id) p Y ≤ 0 else
      id = 1 ∨ ∀ l ∈ auxiliaryArgs id, l.Holds (extendValuation p Y (baseValuation p Y))) ↔ _
    simp [haux, hnot]
  rw [heq]
  constructor <;> intro h l hl
  · exact (evalLit_extend_once_iff_twice p Y l (hdepth l hl)).mp (h l hl)
  · exact (evalLit_extend_once_iff_twice p Y l (hdepth l hl)).mpr (h l hl)

private theorem negHolds_iff_not {valuation : ℕ → Prop} (l : Lit) :
    l.neg.Holds valuation ↔ ¬ l.Holds valuation := by
  classical
  cases l with
  | mk atom polarity => cases polarity <;> simp [Lit.Holds, Lit.neg]

theorem andForward_holds {valuation : ℕ → Prop} (id : ℕ) (args : Clause) (l : Lit)
    (hl : l ∈ args) (hdef : valuation id ↔ ∀ a ∈ args, a.Holds valuation) :
    Clause.Holds valuation [⟨id, false⟩, l] := by
  classical
  by_cases h : valuation id
  · exact ⟨l, by simp, hdef.mp h l hl⟩
  · exact ⟨⟨id, false⟩, by simp, by simpa [Lit.Holds] using h⟩

theorem andBackward_holds {valuation : ℕ → Prop} (id : ℕ) (args : Clause)
    (hdef : valuation id ↔ ∀ a ∈ args, a.Holds valuation) :
    Clause.Holds valuation (⟨id, true⟩ :: args.map Lit.neg) := by
  classical
  by_cases h : valuation id
  · exact ⟨⟨id, true⟩, by simp, by simpa [Lit.Holds] using h⟩
  · have hnot : ¬ ∀ a ∈ args, a.Holds valuation := fun hall => h (hdef.mpr hall)
    push_neg at hnot
    obtain ⟨l, hl, hf⟩ := hnot
    exact ⟨l.neg, List.mem_cons_of_mem _ (List.mem_map_of_mem hl), (negHolds_iff_not l).mpr hf⟩

theorem requireSome_holds {valuation : ℕ → Prop} (id : ℕ) (args : Clause)
    (hdef : valuation id ↔ ∀ a ∈ args, a.neg.Holds valuation)
    (hs : Clause.Holds valuation args) :
    Clause.Holds valuation [⟨id, false⟩] := by
  obtain ⟨l, hl, ht⟩ := hs
  have hf : ¬ valuation id := fun h => (negHolds_iff_not l).mp (hdef.mp h l hl) ht
  exact ⟨⟨id, false⟩, by simp, by simpa [Lit.Holds] using hf⟩

end Ponds.FourPlayersThree
