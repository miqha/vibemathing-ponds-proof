import Certificates

/-!
Kernel replay of indexed proofs. A clause is a bit set with adjacent bits
for an atom and its negation. A logical hint names a prior clause and a
proposed unit literal. The kernel checks inclusion and the order of every
reference. A zero pivot requests a conflict, not a propagation.
-/

namespace Ponds.Certificates.BitReplay

def code (l : Lit) : ℕ := 2 * l.atom + if l.positive then 0 else 1

private def flip (u : ℕ) : ℕ := if u % 2 = 0 then u + 1 else u - 1

private theorem code_neg (l : Lit) : code l.neg = flip (code l) := by
  cases l with
  | mk atom sign => cases sign <;> simp [Lit.neg, code, flip]

private theorem code_injective : Function.Injective code := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  cases a <;> cases b <;> simp [code] at h ⊢ <;> omega

def Holds (v : ℕ → Prop) (bits : ℕ) : Prop :=
  ∃ l : Lit, bits.testBit (code l) = true ∧ l.Holds v

def includes (bits : ℕ) (c : Clause) : Bool :=
  c.all fun l => bits.testBit (code l)

private theorem includes_sound {v : ℕ → Prop} {bits : ℕ} {c : Clause}
    (h : includes bits c = true) (hc : c.Holds v) : Holds v bits := by
  obtain ⟨l, hl, hv⟩ := hc
  exact ⟨l, List.all_eq_true.mp h l hl, hv⟩

private theorem subset_sound {a b : ℕ} (h : a &&& b = a) {v : ℕ → Prop}
    (ha : Holds v a) : Holds v b := by
  obtain ⟨l, hl, hv⟩ := ha
  have he := congrArg (fun x : ℕ => x.testBit (code l)) h
  exact ⟨l, by simpa [hl] using he, hv⟩

private theorem unit_sound {v : ℕ → Prop} {bits pivot : ℕ}
    (h : Holds v (bits ||| 2 ^ pivot)) (hf : ¬ Holds v bits) :
    ¬ Holds v (bits ||| 2 ^ flip pivot) := by
  obtain ⟨l, hl, hv⟩ := h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hl
  have he := hl.resolve_left (fun hm => hf ⟨l, hm, hv⟩)
  subst pivot
  rintro ⟨k, hk, hkv⟩
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hk
  have he' := hk.resolve_left (fun hm => hf ⟨k, hm, hkv⟩)
  rw [← code_neg] at he'
  rw [← code_injective he'] at hkv
  exact Lit.not_holds_neg hv hkv

/-- Least significant fields first, 14 bits for the reference and 12 for
the proposed pivot. Either insufficient fuel or a forward reference fails. -/
def propagate (lookup : ℕ → ℕ) (bound : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, hints, bits =>
    let ref := hints % 16384
    let pivot := hints / 16384 % 4096
    let prev := lookup ref
    decide (ref < bound) &&
      if pivot = 0 then (prev &&& bits) == prev
      else ((prev &&& (bits ||| 2 ^ pivot)) == prev) &&
        propagate lookup bound n (hints / 67108864) (bits ||| 2 ^ flip pivot)

theorem propagate_sound {v : ℕ → Prop} {lookup : ℕ → ℕ} {bound : ℕ}
    (previous : ∀ i < bound, Holds v (lookup i)) {n hints bits : ℕ}
    (h : propagate lookup bound n hints bits = true) : Holds v bits := by
  induction n generalizing hints bits with
  | zero => simp [propagate] at h
  | succ n ih =>
    rw [propagate] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := previous _ h.1
    have hstep := h.2
    split at hstep
    · exact subset_sound (beq_iff_eq.mp hstep) hp
    · rw [Bool.and_eq_true] at hstep
      by_contra hf
      exact unit_sound (subset_sound (beq_iff_eq.mp hstep.1) hp) hf (ih hstep.2)

structure Proof where
  initialCount : ℕ
  arithmeticCount : ℕ
  size : ℕ
  initial : ℕ → Option Clause
  step : ℕ → Option TraceStep
  arithmetic : Clause → List ℕ → Bool
  mask : ℕ → ℕ
  hints : ℕ → ℕ

namespace Proof

def check (p : Proof) (i : ℕ) : Bool :=
  if i < p.initialCount then
    match p.initial i with
    | none => false
    | some c => includes (p.mask i) c
  else if i < p.initialCount + p.arithmeticCount then
    match p.step (i - p.initialCount) with
    | some (.arithmetic c w) => p.arithmetic c w && includes (p.mask i) c
    | _ => false
  else
    let packed := p.hints (i - (p.initialCount + p.arithmeticCount))
    propagate p.mask i (packed % 256) (packed / 256) (p.mask i)

def block (p : Proof) (start count : ℕ) : Bool :=
  (List.range' start count).all p.check

def Checked (p : Proof) (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → p.check i = true

theorem of_block {p : Proof} {start count : ℕ} (h : p.block start count = true) :
    p.Checked start (start + count) :=
  fun i hl hu => List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hl, hu⟩)

theorem Checked.join {p : Proof} {start mid stop : ℕ}
    (left : p.Checked start mid) (right : p.Checked mid stop) : p.Checked start stop := by
  intro i hl hu
  rcases lt_or_ge i mid with hi | hi
  · exact left i hl hi
  · exact right i hi hu

theorem sound (p : Proof) (v : ℕ → Prop)
    (initial : ∀ i c, i < p.initialCount → p.initial i = some c → c.Holds v)
    (arithmetic : ∀ {c w}, p.arithmetic c w = true → c.Holds v)
    (checked : ∀ i < p.size, p.check i = true)
    (last : ℕ) (hlast : last < p.size) (empty : p.mask last = 0) : False := by
  have good (i : ℕ) (hi : i < p.size) : Holds v (p.mask i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have h := checked i hi
      unfold check at h
      split at h
      · rename_i hlt
        cases he : p.initial i with
        | none => simp [he] at h
        | some c => exact includes_sound (by simpa only [he] using h) (initial i c hlt he)
      · split at h
        · cases he : p.step (i - p.initialCount) with
          | none => simp [he] at h
          | some step =>
            cases step with
            | logical => simp [he] at h
            | arithmetic c w =>
              simp only [he, Bool.and_eq_true] at h
              exact includes_sound h.2 (arithmetic h.1)
        · exact propagate_sound (fun k hk => ih k hk (hk.trans hi)) h
  have hf := good last hlast
  rw [empty] at hf
  simp [Holds] at hf

end Proof
end Ponds.Certificates.BitReplay
