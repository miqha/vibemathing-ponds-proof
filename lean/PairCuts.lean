import FivePlayersPairs
import Mathlib.Data.Prod.Lex

/-!
Cuts in the ordered list of two-resource players, following
experiments/scales1214/online.md, equations (1) to (6).
Ties of ratios are broken by the player index throughout.
-/

namespace Ponds.Pairs.Data

open Finset

variable {n : ℕ} (d : Data n)

noncomputable def H (C : Finset (Fin n)) (c p : ℝ) := d.r * d.X C + c * (p + d.Y C)

noncomputable def rank (i : Fin n) : ℝ ×ₗ Fin n := toLex (d.ratio i, i)

theorem ratio_pos (i) : 0 < d.ratio i := div_pos (d.apos i) (d.bpos i)

theorem ratio_mul (i) : d.ratio i * d.b i = d.a i :=
  div_mul_cancel₀ _ (d.bpos i).ne'

theorem rank_mono {i k} (h : d.rank i ≤ d.rank k) : d.ratio i ≤ d.ratio k :=
  (Prod.Lex.toLex_le_toLex.mp h).elim le_of_lt (fun he => he.1.le)

theorem rank_inj : Function.Injective d.rank :=
  fun _ _ he => congrArg (fun z : ℝ ×ₗ Fin n => (ofLex z).2) he

theorem H_mono {C D : Finset (Fin n)} {c z p : ℝ} (hp : 0 ≤ p) (hcd : C ⊆ D)
    (hc : 0 < c) (hcz : c ≤ z) : d.H C c p ≤ d.H D z p := by
  have hr := d.rpos
  have hy := d.Y_nonneg C
  have hx := d.X_mono hcd
  have h := d.Y_mono hcd
  have hz := hc.le.trans hcz
  unfold H
  gcongr

theorem H_p {C : Finset (Fin n)} {c p q : ℝ} (hc : 0 < c) (h : q ≤ p) :
    d.H C c q ≤ d.H C c p :=
  add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right h _) hc.le) _

theorem H_strict {C D : Finset (Fin n)} {c z p : ℝ} (hp : 0 ≤ p) (hcd : C ⊂ D)
    (hc : 0 < c) (hcz : c ≤ z) : d.H C c p < d.H D z p := by
  obtain ⟨i, hi, hn⟩ := not_subset.mp hcd.2
  have hx : d.X C < d.X D :=
    sum_lt_sum_of_subset hcd.1 hi hn (d.apos i) (fun k _ _ => (d.apos k).le)
  have hy := d.Y_mono hcd.1
  apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx d.rpos)
  exact mul_le_mul hcz (add_le_add_left hy _) (add_nonneg hp (d.Y_nonneg C))
    (hc.le.trans hcz)

/-- C is a prefix and c separates the ratios on either side. -/
structure Cut (G C : Finset (Fin n)) (c : ℝ) : Prop where
  sub : C ⊆ G
  pos : 0 < c
  low : ∀ i ∈ C, d.ratio i ≤ c
  high : ∀ i ∈ G, i ∉ C → c ≤ d.ratio i
  ordered : ∀ i ∈ C, ∀ k ∈ G, k ∉ C → d.rank i < d.rank k

noncomputable def before (G : Finset (Fin n)) (i : Fin n) :=
  G.filter fun k => d.rank k < d.rank i

noncomputable def after (G : Finset (Fin n)) (i : Fin n) := insert i (d.before G i)

@[simp] theorem not_before (G i) : i ∉ d.before G i := by simp [before]

theorem before_cut (G i) : d.Cut G (d.before G i) (d.ratio i) := by
  have h {k} (hk : k ∈ G) (hne : k ∉ d.before G i) : d.rank i ≤ d.rank k :=
    le_of_not_gt fun hlt => hne (mem_filter.mpr ⟨hk, hlt⟩)
  exact ⟨filter_subset _ _, d.ratio_pos _,
    fun _ hk => d.rank_mono (mem_filter.mp hk).2.le,
    fun _ hk hne => d.rank_mono (h hk hne),
    fun _ hk _ hl hn => (mem_filter.mp hk).2.trans_le (h hl hn)⟩

theorem mem_after {G i k} (hi : i ∈ G) :
    k ∈ d.after G i ↔ k ∈ G ∧ d.rank k ≤ d.rank i := by
  rw [after, mem_insert, before, mem_filter]
  constructor
  · rintro (rfl | ⟨hk, h⟩)
    · exact ⟨hi, le_rfl⟩
    · exact ⟨hk, h.le⟩
  · rintro ⟨hk, h⟩
    exact h.eq_or_lt.imp (fun he => d.rank_inj he) (fun hlt => ⟨hk, hlt⟩)

theorem after_cut {G i} (hi : i ∈ G) : d.Cut G (d.after G i) (d.ratio i) := by
  have h {k} (hk : k ∈ G) (hne : k ∉ d.after G i) : d.rank i < d.rank k :=
    lt_of_not_ge fun hle => hne ((d.mem_after hi).mpr ⟨hk, hle⟩)
  exact ⟨fun _ hk => ((d.mem_after hi).mp hk).1, d.ratio_pos _,
    fun _ hk => d.rank_mono ((d.mem_after hi).mp hk).2,
    fun _ hk hne => d.rank_mono (h hk hne).le,
    fun _ hk _ hl hn => (((d.mem_after hi).mp hk).2).trans_lt (h hl hn)⟩

theorem before_erase {G i} : d.Cut (G.erase i) (d.before G i) (d.ratio i) := by
  have h := d.before_cut G i
  exact ⟨fun k hk => mem_erase.mpr ⟨fun he => d.not_before G i (he ▸ hk), h.sub hk⟩,
    h.pos, h.low, fun k hk => h.high k (mem_of_mem_erase hk),
    fun k hk l hl => h.ordered k hk l (mem_of_mem_erase hl)⟩

theorem X_after (G i) : d.X (d.after G i) = d.X (d.before G i) + d.a i := by
  rw [after, X, sum_insert (d.not_before _ _), add_comm, X]

theorem Y_after (G i) : d.Y (d.after G i) = d.Y (d.before G i) + d.b i := by
  rw [after, Y, sum_insert (d.not_before _ _), add_comm, Y]

theorem H_after (G i p) :
    d.H (d.after G i) (d.ratio i) p =
      d.H (d.before G i) (d.ratio i) p + d.a i + d.r * d.a i := by
  rw [H, H, X_after, Y_after]
  linarith only [d.ratio_mul i]

variable {d} {G C D S : Finset (Fin n)} {c z p q t u : ℝ} {i : Fin n}

theorem Cut.before_of_not_mem (cut : d.Cut G C c) (hi : i ∈ G) (hne : i ∉ C) :
    C ⊆ d.before G i :=
  fun k hk => mem_filter.mpr ⟨cut.sub hk, cut.ordered k hk i hi hne⟩

theorem Cut.after_of_mem (cut : d.Cut G C c) (hi : i ∈ C) : d.after G i ⊆ C := by
  intro k hk
  obtain ⟨hkg, hle⟩ := (d.mem_after (cut.sub hi)).mp hk
  exact Classical.byContradiction fun hn => not_lt_of_ge hle (cut.ordered i hi k hkg hn)

theorem Cut.nested (h : d.Cut G C c) (k : d.Cut G D z) : C ⊆ D ∨ D ⊆ C := by
  by_contra! hne
  obtain ⟨i, hi, hi'⟩ := not_subset.mp hne.1
  obtain ⟨j, hj, hj'⟩ := not_subset.mp hne.2
  exact lt_asymm (h.ordered i hi j (k.sub hj) hj') (k.ordered j hj i (h.sub hi) hi')

theorem Cut.difference (h : d.Cut G C c) (hs : S ⊆ G) :
    c * (d.Y S - d.Y C) ≤ d.X S - d.X C := by
  have pos : c * d.Y (S \ C) ≤ d.X (S \ C) := by
    rw [Y, mul_sum]
    apply sum_le_sum
    intro k hk
    obtain ⟨hks, hkc⟩ := mem_sdiff.mp hk
    exact (mul_le_mul_of_nonneg_right (h.high k (hs hks) hkc) (d.bpos k).le).trans_eq
      (d.ratio_mul k)
  have neg : d.X (C \ S) ≤ c * d.Y (C \ S) := by
    rw [Y, mul_sum]
    apply sum_le_sum
    intro k hk
    exact (d.ratio_mul k).symm.trans_le
      (mul_le_mul_of_nonneg_right (h.low k (mem_sdiff.mp hk).1) (d.bpos k).le)
  have mass (f : Fin n → ℝ) :
      ∑ i ∈ S, f i - ∑ i ∈ C, f i = ∑ i ∈ S \ C, f i - ∑ i ∈ C \ S, f i := by
    have split (U V : Finset (Fin n)) :
        ∑ i ∈ U \ V, f i + ∑ i ∈ U ∩ V, f i = ∑ i ∈ U, f i := by
      rw [← sum_union (by exact disjoint_left.mpr fun k hk hl =>
        (mem_sdiff.mp hk).2 (mem_inter.mp hl).2), sdiff_union_inter]
    have h₁ := split S C
    have h₂ := split C S
    rw [inter_comm] at h₂
    linarith
  unfold X Y at *
  rw [mass, mass d.a, mul_sub]
  exact sub_le_sub pos neg

/-- Left transfer, also used to compare the bounds on the next step. -/
theorem Cut.transfer_left (b : d.Cut G D z) (hcd : C ⊆ D) (hcz : c ≤ z) (hp : 0 ≤ p) :
    d.X D - d.X C ≤ z * (p + d.Y D) - c * (p + d.Y C) := by
  have h := b.difference (hcd.trans b.sub)
  linarith only [h, mul_nonneg (sub_nonneg.mpr hcz) (add_nonneg hp (d.Y_nonneg C))]

/-- Right transfer uses t ≥ r * X G, the nonnegativity of the first background. -/
theorem Cut.transfer_right (a : d.Cut G C c) (hcd : C ⊆ D) (hd : D ⊆ G) (hcz : c ≤ z)
    (ht : d.r * d.X G ≤ t) (h : d.r * c * (d.Y C - d.Y S) ≤ d.H C c p - t) :
    d.r * z * (d.Y D - d.Y S) ≤ d.H D z p - t := by
  have h₁ := mul_le_mul_of_nonneg_left (a.difference hd) d.rpos.le
  have h₂ := (mul_le_mul_of_nonneg_left (d.X_mono hd) d.rpos.le).trans ht
  unfold H at *
  have h₃ : d.r * (d.Y D - d.Y S) ≤ p + d.Y C := by
    apply le_of_mul_le_mul_left _ a.pos
    linarith only [h, h₁, h₂]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hcz)
  have h₅ := mul_le_mul_of_nonneg_left (d.Y_mono hcd) (a.pos.le.trans hcz)
  linarith only [h, h₁, h₄, h₅]

/-- Between the two cut values of player i we use the smaller group. -/
structure Inside (d : Data n) (G : Finset (Fin n)) (t p : ℝ) (i : Fin n) : Prop where
  mem : i ∈ G
  left : d.H (d.before G i) (d.ratio i) p < t
  right : t < d.H (d.after G i) (d.ratio i) p

theorem Inside.unused {k : Fin n} (h : d.Inside G t p i) (hp : 0 ≤ p)
    (hle : d.rank i < d.rank k) :
    t < d.H (d.before G k) (d.ratio k) p :=
  h.right.trans_le (d.H_mono hp ((d.before_cut G k).after_of_mem
    (mem_filter.mpr ⟨h.mem, hle⟩)) (d.ratio_pos _) (d.rank_mono hle.le))

theorem Inside.unique {k : Fin n} (h : d.Inside G t p i) (hk : d.Inside G t p k) (hp : 0 ≤ p) :
    i = k := by
  rcases lt_trichotomy (d.rank i) (d.rank k) with hlt | he | hgt
  · exact (not_lt_of_ge (h.unused hp hlt).le hk.left).elim
  · exact d.rank_inj he
  · exact (not_lt_of_ge (hk.unused hp hgt).le h.left).elim

/-- Outside every open player interval, a prefix itself is an equilibrium. -/
structure Gap (d : Data n) (G : Finset (Fin n)) (t p : ℝ) (S : Finset (Fin n)) : Prop where
  sub : S ⊆ G
  ordered : ∀ i ∈ S, ∀ k ∈ G, k ∉ S → d.rank i < d.rank k
  low : ∀ i ∈ S, d.H S (d.ratio i) p ≤ t
  high : ∀ i ∈ G, i ∉ S → t ≤ d.H S (d.ratio i) p

theorem locate (d : Data n) (G : Finset (Fin n)) (t : ℝ) (hp : 0 ≤ p) :
    (∃ i, d.Inside G t p i) ∨ ∃ S, d.Gap G t p S := by
  classical
  by_cases hi : ∃ i, d.Inside G t p i
  · exact Or.inl hi
  let S := G.filter fun k => d.H (d.after G k) (d.ratio k) p ≤ t
  have hs : S ⊆ G := filter_subset _ _
  right
  refine ⟨S, hs, ?_, ?_, ?_⟩
  · intro i hi k hk hn
    by_contra! hle
    have hsub : d.after G k ⊆ d.after G i := fun l hl => by
      obtain ⟨hlg, hr⟩ := (d.mem_after hk).mp hl
      exact (d.mem_after (hs hi)).mpr ⟨hlg, hr.trans hle⟩
    exact hn (mem_filter.mpr ⟨hk, (d.H_mono hp hsub (d.ratio_pos k)
      (d.rank_mono hle)).trans (mem_filter.mp hi).2⟩)
  · intro i h
    obtain ⟨k, hk, hmax⟩ := exists_max_image S d.rank ⟨i, h⟩
    have hsub : S ⊆ d.after G k :=
      fun l hl => (d.mem_after (hs hk)).mpr ⟨hs hl, hmax l hl⟩
    exact (d.H_mono hp hsub (d.ratio_pos i) (d.rank_mono (hmax i h))).trans
      (mem_filter.mp hk).2
  · intro i h hn
    obtain ⟨k, hk, hmin⟩ := exists_min_image (G \ S) d.rank ⟨i, mem_sdiff.mpr ⟨h, hn⟩⟩
    obtain ⟨hkg, hkn⟩ := mem_sdiff.mp hk
    have high : t ≤ d.H (d.before G k) (d.ratio k) p := by
      by_contra! hlt
      exact hi ⟨k, hkg, hlt, lt_of_not_ge (fun he => hkn (mem_filter.mpr ⟨hkg, he⟩))⟩
    have hsub : d.before G k ⊆ S := by
      intro l hl
      obtain ⟨hlg, hlt⟩ := mem_filter.mp hl
      exact Classical.byContradiction fun hne =>
        not_lt_of_ge (hmin l (mem_sdiff.mpr ⟨hlg, hne⟩)) hlt
    exact high.trans (d.H_mono hp hsub (d.ratio_pos k)
      (d.rank_mono (hmin i (mem_sdiff.mpr ⟨h, hn⟩))))

end Ponds.Pairs.Data
