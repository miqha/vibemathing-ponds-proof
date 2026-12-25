import PairCuts

/-!
For a discrete monotone step we carry an upper bound W for X. At a cut
already reached, the new bound can increase only up to the value of E at
the new input with the previous X. This replaces a supremum along an
interpolating segment in the two-resource argument.
-/

namespace Ponds.Pairs.Data

open Finset

variable {n : ℕ}

structure Bounds (d : Data n) (G : Finset (Fin n)) (t p : ℝ) (S : Finset (Fin n)) (W : ℝ) :
    Prop where
  valid : d.r * d.X G ≤ t
  nonneg : 0 ≤ p
  stable : d.Stable G t p S
  cap : d.X S ≤ W
  left : ∀ {C c}, d.Cut G C c → d.H C c p ≤ t →
    d.X C ≤ d.X S ∧ d.Y C ≤ d.Y S ∧ W ≤ d.X C + t - d.H C c p
  right : ∀ {C c}, d.Cut G C c → t ≤ d.H C c p → d.X S ≤ d.X C ∧ d.Y S ≤ d.Y C

def Fresh (d : Data n) (G : Finset (Fin n)) (t p : ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ {C c}, d.Cut G C c → t ≤ d.H C c p →
    d.r * c * (d.Y C - d.Y S) ≤ d.H C c p - t

noncomputable def E (d : Data n) (C : Finset (Fin n)) (c u q : ℝ) (S : Finset (Fin n)) :=
  d.X C + u - d.H C c q + d.r * (d.X C - d.X S)

def Advance (d : Data n) (G S : Finset (Fin n)) (W u q V : ℝ) : Prop :=
  ∀ {C c}, d.Cut G C c → d.H C c q ≤ u → V ≤ W ∨ V ≤ d.E C c u q S

variable {d : Data n} {G C S T : Finset (Fin n)} {c t p u q W V : ℝ} {i : Fin n}

theorem Gap.left (g : d.Gap G u q T) (hq : 0 ≤ q) (a : d.Cut G C c)
    (h : d.H C c q ≤ u) :
    C ⊆ T ∧ d.X T ≤ d.E C c u q T := by
  have sub : C ⊆ T := by
    intro k hk
    by_contra hn
    have hc : T ⊂ C := by
      refine ⟨?_, fun he => hn (he hk)⟩
      intro l hl
      by_contra hne
      exact lt_asymm (g.ordered l hl k (a.sub hk) hn) (a.ordered k hk l (g.sub hl) hne)
    exact not_lt_of_ge (h.trans (g.high k (a.sub hk) hn))
      (d.H_strict hq hc (d.ratio_pos k) (a.low k hk))
  refine ⟨sub, ?_⟩
  by_cases he : T ⊆ C
  · have eq := Subset.antisymm sub he
    subst T
    unfold E
    linarith
  obtain ⟨i, hi, hn⟩ := not_subset.mp he
  obtain ⟨j, hj, hmax⟩ := exists_max_image T d.ratio ⟨i, hi⟩
  have b : d.Cut G T (d.ratio j) :=
    ⟨g.sub, d.ratio_pos j, hmax, fun k hk hout => d.rank_mono (g.ordered j hj k hk hout).le,
      g.ordered⟩
  have transfer := b.transfer_left sub ((a.high i (g.sub hi) hn).trans (hmax i hi)) hq
  have lower := g.low j hj
  unfold E H at *
  linarith only [transfer, lower]

theorem Gap.right (g : d.Gap G t p T) (hp : 0 ≤ p) (a : d.Cut G C c)
    (h : t ≤ d.H C c p) : T ⊆ C := by
  intro k hk
  by_contra hn
  have hc : C ⊂ T := by
    refine ⟨?_, fun he => hn (he hk)⟩
    intro l hl
    by_contra hne
    exact lt_asymm (a.ordered l hl k (g.sub hk) hn) (g.ordered k hk l (a.sub hl) hne)
  exact not_lt_of_ge ((g.low k hk).trans h)
    (d.H_strict hp hc a.pos (a.high k (g.sub hk) hn))

theorem Gap.upper_cut (g : d.Gap G u q T) (hne : ¬ G ⊆ T) :
    ∃ z, d.Cut G T z ∧ u ≤ d.H T z q := by
  obtain ⟨i, hi, hn⟩ := not_subset.mp hne
  obtain ⟨k, hk, hmin⟩ := exists_min_image (G \ T) d.ratio ⟨i, mem_sdiff.mpr ⟨hi, hn⟩⟩
  obtain ⟨hkg, hkn⟩ := mem_sdiff.mp hk
  exact ⟨_, ⟨g.sub, d.ratio_pos k, fun l hl => d.rank_mono (g.ordered l hl k hkg hkn).le,
    fun l hl hout => hmin l (mem_sdiff.mpr ⟨hl, hout⟩), g.ordered⟩, g.high k hkg hkn⟩

theorem Gap.bounds (g : d.Gap G t p T) (ht : d.r * d.X G ≤ t) (hp : 0 ≤ p) :
    d.Bounds G t p T (d.X T) := by
  refine ⟨ht, hp, ⟨g.sub, ?_, ?_⟩, le_rfl, ?_, ?_⟩
  · intro k hk hn
    exact (g.high k hk hn).trans (le_add_of_nonneg_right (d.apos k).le)
  · intro k hk
    exact (g.low k hk).trans (le_add_of_nonneg_right (mul_pos d.rpos (d.apos k)).le)
  · intro C c a h
    obtain ⟨hs, he⟩ := g.left hp a h
    refine ⟨d.X_mono hs, d.Y_mono hs, ?_⟩
    unfold E at he
    linarith only [he, mul_nonneg d.rpos.le (sub_nonneg.mpr (d.X_mono hs))]
  · intro C c a h
    exact ⟨d.X_mono (g.right hp a h), d.Y_mono (g.right hp a h)⟩

theorem Gap.fresh (g : d.Gap G t p T) (ht : d.r * d.X G ≤ t) (hp : 0 ≤ p) :
    d.Fresh G t p T := by
  intro C c a h
  have htc := g.right hp a h
  by_cases he : C ⊆ T
  · have eq := Subset.antisymm htc he
    subst T
    simpa using sub_nonneg.mpr h
  obtain ⟨k, hk, hn⟩ := not_subset.mp he
  obtain ⟨z, b, hz⟩ := g.upper_cut (fun hsub => hn (hsub (a.sub hk)))
  exact b.transfer_right htc a.sub ((b.high k (a.sub hk) hn).trans (a.low k hk)) ht
    (by simpa using sub_nonneg.mpr hz)

theorem Gap.later (g : d.Gap G u q T) (hq : 0 ≤ q) (old : d.Bounds G t p S W)
    (htu : t ≤ u) (hqp : q ≤ p) :
    d.X S ≤ d.X T ∧ d.Y S ≤ d.Y T ∧ d.Advance G S W u q (d.X T) := by
  have le : d.X S ≤ d.X T ∧ d.Y S ≤ d.Y T := by
    by_cases h : G ⊆ T
    · exact ⟨d.X_mono (old.stable.sub.trans h), d.Y_mono (old.stable.sub.trans h)⟩
    obtain ⟨z, a, hhigh⟩ := g.upper_cut h
    exact old.right a (htu.trans (hhigh.trans (d.H_p a.pos hqp)))
  refine ⟨le.1, le.2, ?_⟩
  intro C c a h
  right
  have h₁ := (g.left hq a h).2
  unfold E at *
  linarith only [h₁, mul_le_mul_of_nonneg_left le.1 d.rpos.le]

theorem Inside.lower (h : d.Inside G t p i) (hp : 0 ≤ p) (a : d.Cut G C c)
    (he : d.H C c p ≤ t) : C ⊆ d.before G i ∧ c ≤ d.ratio i := by
  have hn : i ∉ C := fun hi => not_lt_of_ge
    ((d.H_mono hp (a.after_of_mem hi) (d.ratio_pos i) (a.low i hi)).trans he) h.right
  exact ⟨a.before_of_not_mem h.mem hn, a.high i h.mem hn⟩

theorem Inside.upper (h : d.Inside G t p i) (hp : 0 ≤ p) (a : d.Cut G C c)
    (he : t ≤ d.H C c p) : d.after G i ⊆ C ∧ d.ratio i ≤ c := by
  have hi : i ∈ C := by
    by_contra hn
    exact not_lt_of_ge (he.trans
      (d.H_mono hp (a.before_of_not_mem h.mem hn) a.pos (a.high i h.mem hn))) h.left
  exact ⟨a.after_of_mem hi, a.low i hi⟩

/-- It suffices to check the two adjacent cuts of the active interval. -/
theorem Inside.bounds (h : d.Inside G t p i) (ht : d.r * d.X G ≤ t) (hp : 0 ≤ p)
    (stay : d.Stable G t p S) (cap : d.X S ≤ W)
    (xl : d.X (d.before G i) ≤ d.X S) (yl : d.Y (d.before G i) ≤ d.Y S)
    (xr : d.X S ≤ d.X (d.after G i)) (yr : d.Y S ≤ d.Y (d.after G i))
    (lim : W ≤ d.X (d.before G i) + t - d.H (d.before G i) (d.ratio i) p) :
    d.Bounds G t p S W := by
  refine ⟨ht, hp, stay, cap, ?_, ?_⟩
  · intro C c a he
    obtain ⟨hs, hle⟩ := h.lower hp a he
    refine ⟨(d.X_mono hs).trans xl, (d.Y_mono hs).trans yl, ?_⟩
    have transfer := (d.before_cut G i).transfer_left hs hle hp
    unfold H at lim ⊢
    linarith only [lim, transfer, mul_le_mul_of_nonneg_left (d.X_mono hs) d.rpos.le]
  · intro C c a he
    obtain ⟨hs, _⟩ := h.upper hp a he
    exact ⟨xr.trans (d.X_mono hs), yr.trans (d.Y_mono hs)⟩

theorem Inside.fresh (h : d.Inside G t p i) (ht : d.r * d.X G ≤ t) (hp : 0 ≤ p)
    (lim : d.r * d.ratio i * (d.Y (d.after G i) - d.Y S) ≤
      d.H (d.after G i) (d.ratio i) p - t) : d.Fresh G t p S := by
  intro C c a he
  obtain ⟨hs, hle⟩ := h.upper hp a he
  exact (d.after_cut h.mem).transfer_right hs a.sub hle ht lim

theorem Inside.advance (h : d.Inside G u q i) (hq : 0 ≤ q)
    (lim : V ≤ W ∨ V ≤ d.E (d.before G i) (d.ratio i) u q S) :
    d.Advance G S W u q V := by
  intro C c a he
  obtain ⟨hs, hle⟩ := h.lower hq a he
  refine lim.imp_right fun h' => ?_
  have transfer := (d.before_cut G i).transfer_left hs hle hq
  unfold E H at h' ⊢
  linarith only [transfer, h']

end Ponds.Pairs.Data
