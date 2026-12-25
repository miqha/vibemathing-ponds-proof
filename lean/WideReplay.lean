import BitReplay
import Batteries.Tactic.OpenPrivate

/-! Indexed replay for larger certificates. The kernel checks the same clause
inclusions and linear witnesses as BitReplay. A hint occupies 36 bits, with
20 bits for the prior index and 16 for a pivot (zero denotes conflict). -/

namespace Ponds.Certificates.WideReplay

open BitReplay (Holds)
open private flip unit_sound subset_sound includes_sound from BitReplay

def propagate (lookup : ℕ → ℕ) (bound : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, hints, bits =>
    let ref := Nat.land hints 1048575
    let pivot := Nat.land (Nat.shiftRight hints 20) 65535
    let prev := lookup ref
    decide (ref < bound) &&
      if pivot = 0 then (prev &&& bits) == prev
      else ((prev &&& (bits ||| 2 ^ pivot)) == prev) &&
        propagate lookup bound n (Nat.shiftRight hints 36) (bits ||| 2 ^ flip pivot)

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

structure Proof extends BitReplay.Proof

namespace Proof

def check (p : Proof) (i : ℕ) : Bool :=
  if i < p.initialCount + p.arithmeticCount then p.toProof.check i
  else
    let packed := p.hints (i - (p.initialCount + p.arithmeticCount))
    propagate p.mask i (Nat.land packed 255) (Nat.shiftRight packed 8) (p.mask i)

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
        unfold BitReplay.Proof.check at h
        rw [if_pos hlt] at h
        split at h
        · rename_i hinit
          cases he : p.initial i with
          | none => simp [he] at h
          | some c => exact includes_sound (by simpa only [he] using h) (initial i c hinit he)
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
end Ponds.Certificates.WideReplay
