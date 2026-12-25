import Certificates

/-! Exact cancellation of sparse integer forms in the kernel.

Evaluate each form at powers of 2^32, keeping the positive and negative
parts separate. The third field bounds the absolute value of every
coefficient, including after weighting a list of rows. The check rejects a
bound reaching the base, so equality of the two integers proves coefficient
equality, even for signed digits. -/

namespace Ponds.Certificates.PackedRows

open Finset

variable {d : ℕ}

def base : ℕ := 4294967296

def polynomial (a : Fin d → ℤ) : ℤ :=
  ∑ i, a i * (base : ℤ) ^ i.val

private theorem unique_zero {a : Fin d → ℤ} (hz : polynomial a = 0)
    (bound : ∀ i, |a i| < (base : ℤ)) : ∀ i, a i = 0 := by
  by_contra! h
  let S := univ.filter fun i => a i ≠ 0
  have hs : S.Nonempty := by simpa [S, Finset.Nonempty] using h
  let k := S.min' hs
  have hk : a k ≠ 0 := (mem_filter.mp (min'_mem S hs)).2
  have hd : (base : ℤ) ^ (k.val + 1) ∣
      ∑ i ∈ univ.erase k, a i * (base : ℤ) ^ i.val := by
    apply Finset.dvd_sum
    intro i hi
    by_cases zero : a i = 0
    · simp [zero]
    have he := (mem_erase.mp hi).1
    have le : k ≤ i := min'_le S i (by simp [S, zero])
    have lt : k.val < i.val := show k < i from lt_of_le_of_ne le he.symm
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ lt) _
  unfold polynomial at hz
  rw [← add_sum_erase _ _ (mem_univ k)] at hz
  have hd' : (base : ℤ) ^ (k.val + 1) ∣ a k * (base : ℤ) ^ k.val := by
    rw [eq_neg_of_add_eq_zero_left hz]
    exact dvd_neg.mpr hd
  rw [pow_succ, mul_comm (a k), mul_dvd_mul_iff_left (pow_ne_zero _ (by decide))] at hd'
  exact hk (Int.eq_zero_of_abs_lt_dvd hd' (bound k))

structure Pack where
  pos : ℕ
  neg : ℕ
  budget : ℕ

namespace Pack

def plus (u v : Pack) : Pack := ⟨u.pos + v.pos, u.neg + v.neg, u.budget + v.budget⟩
def swap (u : Pack) : Pack := ⟨u.neg, u.pos, u.budget⟩
def times (u : Pack) (w : ℕ) : Pack := ⟨w * u.pos, w * u.neg, w * u.budget⟩
def isZero (u : Pack) : Bool := u.budget < base && u.pos == u.neg

structure Represents (u : Pack) (a : Fin d → ℤ) : Prop where
  value : (u.pos : ℤ) - u.neg = polynomial a
  bound : ∀ i, |a i| ≤ (u.budget : ℤ)

variable {u v : Pack} {a b : Fin d → ℤ}

theorem Represents.zero (hu : Represents u a) (hc : u.isZero = true) : ∀ i, a i = 0 := by
  simp only [isZero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  apply unique_zero
  · rw [← hu.value, hc.2, sub_self]
  · exact fun i => (hu.bound i).trans_lt (by exact_mod_cast hc.1)

theorem Represents.plus (hu : Represents u a) (hv : Represents v b) :
    Represents (u.plus v) (fun i => a i + b i) := by
  constructor
  · simp only [Pack.plus, polynomial, add_mul, sum_add_distrib, Nat.cast_add]
    change _ = polynomial a + polynomial b
    rw [← hu.value, ← hv.value]
    ring
  · intro i
    simpa only [Pack.plus, Nat.cast_add] using
      (abs_add_le (a i) (b i)).trans (add_le_add (hu.bound i) (hv.bound i))

theorem Represents.swap (hu : Represents u a) :
    Represents u.swap (fun i => -a i) := by
  constructor
  · simp only [Pack.swap, polynomial, neg_mul, sum_neg_distrib]
    change _ = -polynomial a
    rw [← hu.value, neg_sub]
  · simpa only [Pack.swap, abs_neg] using hu.bound

theorem Represents.times (hu : Represents u a) (w : ℕ) :
    Represents (u.times w) (fun i => w * a i) := by
  constructor
  · simp only [Pack.times, polynomial, Nat.cast_mul, ← mul_sub, hu.value]
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  · intro i
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg w)]
    simpa only [Pack.times, Nat.cast_mul] using
      mul_le_mul_of_nonneg_left (hu.bound i) (Int.natCast_nonneg w)

end Pack

inductive Row (d : ℕ) where
  | basis (i : Fin d)
  | plus (a b : Row d)
  | minus (a b : Row d)

instance : Add (Row d) := ⟨Row.plus⟩
instance : Sub (Row d) := ⟨Row.minus⟩

namespace Row

def coeff : Row d → Fin d → ℤ
  | .basis k, i => if i = k then 1 else 0
  | .plus a b, i => a.coeff i + b.coeff i
  | .minus a b, i => a.coeff i - b.coeff i

def pack : Row d → Pack
  | .basis k => ⟨base ^ k.val, 0, 1⟩
  | .plus a b => a.pack.plus b.pack
  | .minus a b => a.pack.plus b.pack.swap

theorem represents (r : Row d) : r.pack.Represents r.coeff := by
  induction r with
  | basis k =>
    constructor
    · simp [pack, polynomial, coeff, ite_mul]
    · intro i
      by_cases h : i = k <;> simp [h, coeff, pack]
  | plus a b ha hb => exact ha.plus hb
  | minus a b ha hb =>
    simpa only [← sub_eq_add_neg] using ha.plus hb.swap

def eval (x : Fin d → ℝ) (r : Row d) : ℝ := WeightedRow.evaluate r.coeff x

@[simp] theorem eval_basis (k) (x : Fin d → ℝ) : eval x (.basis k) = x k := by
  simp [eval, WeightedRow.evaluate, coeff, ite_mul]

@[simp] theorem eval_add (a b : Row d) (x : Fin d → ℝ) :
    eval x (a + b) = eval x a + eval x b := by
  change eval x (.plus a b) = _
  simp [eval, WeightedRow.evaluate, coeff, add_mul, Finset.sum_add_distrib]

@[simp] theorem eval_sub (a b : Row d) (x : Fin d → ℝ) :
    eval x (a - b) = eval x a - eval x b := by
  change eval x (.minus a b) = _
  simp [eval, WeightedRow.evaluate, coeff, sub_mul, Finset.sum_sub_distrib]

theorem eval_zero {r : Row d} (x : Fin d → ℝ) (hc : r.pack.isZero = true) :
    eval x r = 0 := by
  simp [eval, WeightedRow.evaluate, r.represents.zero hc]

end Row

variable (rows : ℕ → Row d)

def combine : List (Lit × ℕ) → Pack
  | [] => ⟨0, 0, 0⟩
  | (l, w) :: xs =>
    let p := (rows l.atom).pack
    ((if l.positive then p else p.swap).times w).plus (combine xs)

theorem combine_represents (xs : List (Lit × ℕ)) :
    (combine rows xs).Represents (WeightedRow.combine
      (xs.map fun p => makeRow (fun i => (rows i).coeff) p.1 p.2)) := by
  induction xs with
  | nil =>
    constructor
    · simp [combine, WeightedRow.combine, polynomial]
    · simp [combine, WeightedRow.combine]
  | cons p xs ih =>
    obtain ⟨⟨a, sign⟩, w⟩ := p
    have hr := (rows a).represents
    cases sign
    · exact (hr.swap.times w).plus ih
    · exact (hr.times w).plus ih

def check (linear : ℕ → Bool) (c : Clause) (w : List ℕ) : Bool :=
  let xs := c.zip w
  (c.all fun l => linear l.atom) && (combine rows xs).isZero &&
    xs.any fun p => p.1.positive && p.2 != 0

theorem check_sound {linear : ℕ → Bool} {c : Clause} {w : List ℕ}
    (h : check rows linear c w = true) :
    arithmeticCheck linear (fun i => (rows i).coeff) c w = true := by
  simp only [check, Bool.and_eq_true, List.any_eq_true] at h
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h.1.1, ?_⟩, ?_⟩
  · exact List.all_eq_true.mpr fun i _ =>
      beq_iff_eq.mpr ((combine_represents rows (c.zip w)).zero h.1.2 i)
  · obtain ⟨p, hp, ok⟩ := h.2
    exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, Bool.and_eq_true_iff.mpr ok⟩

end Ponds.Certificates.PackedRows
