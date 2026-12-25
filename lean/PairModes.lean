import PairBounds

/-!
One open interval in the two-resource construction. First the pivot stays
on A. Once its switching threshold is reached, it stays on B for the rest
of the interval. The remaining players are selected in the smaller group.
-/

namespace Ponds.Pairs.Data

open Finset

variable {n : ℕ}

structure Plan (d : Data n) (G : Finset (Fin n)) where
  good : ℝ → ℝ → Finset (Fin n) → ℝ → Prop
  sound : ∀ {t p S W}, good t p S W → d.Bounds G t p S W
  start : ∀ t p, d.r * d.X G ≤ t → 0 ≤ p → ∃ S W, good t p S W ∧ d.Fresh G t p S
  step : ∀ {t p S W u q}, good t p S W → t ≤ u → q ≤ p → 0 ≤ q →
    ∃ T V, good u q T V ∧ d.X S ≤ d.X T ∧ d.Y S ≤ d.Y T ∧ d.Advance G S W u q V

variable {d : Data n} {G S T : Finset (Fin n)} {i : Fin n} {t p u q W V : ℝ}

theorem insert_X (hi : i ∉ S) : d.X (insert i S) = d.X S + d.a i := by
  rw [X, sum_insert hi, add_comm, X]

theorem insert_Y (hi : i ∉ S) : d.Y (insert i S) = d.Y S + d.b i := by
  rw [Y, sum_insert hi, add_comm, Y]

theorem Stable.missing (h : d.Stable (G.erase i) t p S) : i ∉ S :=
  fun hi => not_mem_erase i G (h.sub hi)

theorem Stable.restore_first (h : d.Stable (G.erase i) t p S)
    (stay : t ≤ d.H S (d.ratio i) p + d.a i) : d.Stable G t p S := by
  refine ⟨h.sub.trans (erase_subset _ _), ?_, h.second⟩
  intro k hk hn
  by_cases he : k = i
  · subst k
    exact stay
  exact h.first k (mem_erase.mpr ⟨he, hk⟩) hn

theorem Stable.restore_second (hi : i ∈ G)
    (h : d.Stable (G.erase i) (t - d.r * d.a i) (p + d.b i) S)
    (stay : d.H (insert i S) (d.ratio i) p ≤ t + d.r * d.a i) :
    d.Stable G t p (insert i S) := by
  have shift (k) : d.H (insert i S) (d.ratio k) p =
      d.H S (d.ratio k) (p + d.b i) + d.r * d.a i := by
    rw [H, H, insert_X h.missing, insert_Y h.missing]
    ring
  refine ⟨insert_subset hi (h.sub.trans (erase_subset _ _)), ?_, ?_⟩
  · intro k hk hn
    simp only [mem_insert, not_or] at hn
    change t ≤ d.H _ _ _ + _
    rw [shift]
    have h₁ := h.first k (mem_erase.mpr ⟨hn.1, hk⟩) hn.2
    unfold H
    linarith only [h₁]
  · intro k hk
    rcases mem_insert.mp hk with rfl | hin
    · exact stay
    change d.H _ _ _ ≤ _
    rw [shift]
    unfold H
    linarith only [h.second k hin]

/-- Switch when the new t reaches this value computed with the previous X. -/
noncomputable def threshold (d : Data n) (G : Finset (Fin n)) (i : Fin n)
    (p : ℝ) (S : Finset (Fin n)) :=
  d.H (d.before G i) (d.ratio i) p + d.a i + d.r * (d.X S - d.X (d.before G i))

inductive Mode (R : d.Plan (G.erase i)) (t p : ℝ) : Finset (Fin n) → ℝ → Prop where
  | first {S W} (good : R.good t p S W) (cap : W ≤ d.X (d.after G i))
      (safe : t ≤ d.threshold G i p S) : Mode R t p S W
  | second {S W} (good : R.good (t - d.r * d.a i) (p + d.b i) S W)
      (enter : d.H (d.before G i) (d.ratio i) p + d.a i ≤ t)
      (yl : d.Y (d.before G i) ≤ d.Y (insert i S)) :
      Mode R t p (insert i S) (d.X (d.after G i))

variable {R : d.Plan (G.erase i)}

theorem inside_shift (_h : d.Inside G t p i) :
    d.H (d.before G i) (d.ratio i) (p + d.b i) - (t - d.r * d.a i) =
    d.H (d.after G i) (d.ratio i) p - t := by
  rw [H_after]
  unfold H
  linarith only [d.ratio_mul i]

theorem inside_input (h : d.Inside G t p i) (ht : d.r * d.X G ≤ t) :
    d.r * d.X (G.erase i) ≤ t - d.r * d.a i := by
  have he : d.X (G.erase i) + d.a i = d.X G := sum_erase_add _ d.a h.mem
  rw [← he] at ht
  linarith

theorem Mode.bounds (m : Mode R t p S W) (h : d.Inside G t p i)
    (ht : d.r * d.X G ≤ t) (hp : 0 ≤ p) : d.Bounds G t p S W := by
  have a : d.Cut (G.erase i) (d.before G i) (d.ratio i) := d.before_erase
  cases m with
  | @first S W good cap safe =>
    have b := R.sound good
    obtain ⟨xl, yl, lim⟩ := b.left a h.left.le
    have xr := b.cap.trans cap
    have yr : d.Y S ≤ d.Y (d.after G i) := by
      have diff := a.difference b.stable.sub
      rw [Y_after]
      rw [X_after] at xr
      apply le_of_mul_le_mul_left _ (d.ratio_pos i)
      linarith only [diff, xr, d.ratio_mul i]
    refine h.bounds ht hp (b.stable.restore_first ?_) b.cap xl yl xr yr lim
    unfold threshold H at *
    linarith only [safe, mul_le_mul_of_nonneg_left yl (d.ratio_pos i).le]
  | @second S W good enter yl =>
    have b := R.sound good
    have hi := b.stable.missing
    have hlim : t - d.r * d.a i ≤ d.H (d.before G i) (d.ratio i) (p + d.b i) := by
      linarith only [inside_shift h, h.right]
    obtain ⟨x, y⟩ := b.right a hlim
    have xr : d.X (insert i S) ≤ d.X (d.after G i) := by
      rw [insert_X hi, X_after]
      exact add_le_add_right x _
    have yr : d.Y (insert i S) ≤ d.Y (d.after G i) := by
      rw [insert_Y hi, Y_after]
      exact add_le_add_right y _
    have sub := insert_subset h.mem (b.stable.sub.trans (erase_subset _ _))
    have xl := sub_nonneg.mp ((mul_nonneg (d.ratio_pos i).le (sub_nonneg.mpr yl)).trans
      ((d.before_cut G i).difference sub))
    refine h.bounds ht hp (b.stable.restore_second h.mem ?_) xr xl yl xr yr ?_
    · have hset := d.H_after G i p
      unfold H at *
      linarith only [hset, enter, mul_le_mul_of_nonneg_left xr d.rpos.le,
        mul_le_mul_of_nonneg_left yr (d.ratio_pos i).le]
    · rw [X_after]
      linarith only [enter]

/-- Reinitialize the smaller game after sending i to B. The initial bound on
the right cut gives enough second-coordinate mass to dominate the old response. -/
theorem enter_second (R : d.Plan (G.erase i)) (h : d.Inside G t p i)
    (ht : d.r * d.X G ≤ t) (hp : 0 ≤ p)
    (he : d.H (d.before G i) (d.ratio i) p + d.a i ≤ t) :
    ∃ T, Mode R t p T (d.X (d.after G i)) ∧ d.Fresh G t p T ∧
      t - (d.H (d.before G i) (d.ratio i) p + d.a i) ≤
        d.r * d.ratio i * (d.Y T - d.Y (d.before G i)) := by
  obtain ⟨S, W, hs, fresh⟩ := R.start _ _ (inside_input h ht) (add_nonneg hp (d.bpos i).le)
  have hi := (R.sound hs).stable.missing
  have hlim : t - d.r * d.a i ≤ d.H (d.before G i) (d.ratio i) (p + d.b i) := by
    linarith only [inside_shift h, h.right]
  have hy : d.r * d.ratio i * (d.Y (d.after G i) - d.Y (insert i S)) ≤
      d.H (d.after G i) (d.ratio i) p - t := by
    rw [← inside_shift h, Y_after, insert_Y hi, add_sub_add_right_eq_sub]
    exact fresh d.before_erase hlim
  have lower : t - (d.H (d.before G i) (d.ratio i) p + d.a i) ≤
      d.r * d.ratio i * (d.Y (insert i S) - d.Y (d.before G i)) := by
    rw [H_after, Y_after] at hy
    linarith only [hy, congrArg (fun x => d.r * x) (d.ratio_mul i)]
  have yl := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((sub_nonneg.mpr he).trans lower) (mul_pos d.rpos (d.ratio_pos i)))
  exact ⟨_, .second hs he yl, h.fresh ht hp hy, lower⟩

theorem inside_start (R : d.Plan (G.erase i)) (h : d.Inside G t p i)
    (ht : d.r * d.X G ≤ t) (hp : 0 ≤ p) :
    ∃ S W, Mode R t p S W ∧ d.Fresh G t p S := by
  rcases le_total (d.H (d.before G i) (d.ratio i) p + d.a i) t with he | he
  · obtain ⟨T, hm, hf, _⟩ := enter_second R h ht hp he
    exact ⟨_, _, hm, hf⟩
  have hsub := (mul_le_mul_of_nonneg_left (d.X_mono (erase_subset i G)) d.rpos.le).trans ht
  obtain ⟨S, W, hs, _⟩ := R.start _ _ hsub hp
  obtain ⟨xl, yl, lim⟩ := (R.sound hs).left d.before_erase h.left.le
  refine ⟨S, W, .first hs ?_ ?_, h.fresh ht hp ?_⟩
  · rw [X_after]
    linarith only [lim, he]
  · exact he.trans (le_add_of_nonneg_right (mul_nonneg d.rpos.le (sub_nonneg.mpr xl)))
  · rw [H_after, Y_after]
    linarith only [he, mul_le_mul_of_nonneg_left yl (mul_pos d.rpos (d.ratio_pos i)).le,
      congrArg (fun x => d.r * x) (d.ratio_mul i)]

/-- For a step within the same interval, compare the new input with the
threshold evaluated at the old response, before asking for a new one. -/
theorem Mode.step (m : Mode R t p S W) (old : d.Inside G t p i)
    (h : d.Inside G u q i) (hu : d.r * d.X G ≤ u) (htu : t ≤ u)
    (hqp : q ≤ p) (hq : 0 ≤ q) :
    ∃ T V, Mode R u q T V ∧ d.X S ≤ d.X T ∧ d.Y S ≤ d.Y T ∧ d.Advance G S W u q V := by
  have a : d.Cut (G.erase i) (d.before G i) (d.ratio i) := d.before_erase
  cases m with
  | @first S W good cap _ =>
    have b := R.sound good
    have xl := (b.left a old.left.le).1
    rcases le_total (d.threshold G i q S) u with he | he
    · have enter : d.H (d.before G i) (d.ratio i) q + d.a i ≤ u :=
        (le_add_of_nonneg_right (mul_nonneg d.rpos.le (sub_nonneg.mpr xl))).trans he
      obtain ⟨T, hm, _, lower⟩ := enter_second R h hu hq enter
      have bt := hm.bounds h hu hq
      have hx : d.X S - d.X (d.before G i) ≤ d.ratio i * (d.Y T - d.Y (d.before G i)) := by
        apply le_of_mul_le_mul_left _ d.rpos
        unfold threshold at he
        linarith only [lower, he]
      have hy := le_of_mul_le_mul_left ((a.difference b.stable.sub).trans hx) (d.ratio_pos i)
      have hxt := hx.trans ((d.before_cut G i).difference bt.stable.sub)
      refine ⟨_, _, hm, by linarith only [hxt], by linarith only [hy], h.advance hq (Or.inr ?_)⟩
      rw [X_after]
      unfold threshold at he
      unfold E
      linarith only [he]
    · obtain ⟨T, V, hT, hx, hy, advance⟩ := R.step good htu hqp hq
      have bound := advance a h.left.le
      have cap' : V ≤ d.X (d.after G i) := by
        rcases bound with hv | hv
        · exact hv.trans cap
        · rw [X_after]
          unfold E at hv
          unfold threshold at he
          linarith only [he, hv]
      have safe : u ≤ d.threshold G i q T := by
        unfold threshold at he ⊢
        linarith only [he, mul_le_mul_of_nonneg_left hx d.rpos.le]
      exact ⟨_, _, .first hT cap' safe, hx, hy, h.advance hq bound⟩
  | @second S W good enter yl =>
    obtain ⟨T, V, hT, hx, hy, _⟩ := R.step good (sub_le_sub_right htu _)
      (add_le_add_right hqp _) (add_nonneg hq (d.bpos i).le)
    have enter' := ((add_le_add_right (d.H_p (d.ratio_pos i) hqp) (d.a i)).trans enter).trans htu
    have h₁ := (R.sound good).stable.missing
    have h₂ := (R.sound hT).stable.missing
    have ax : d.X (insert i S) ≤ d.X (insert i T) := by
      rw [insert_X h₁, insert_X h₂]
      exact add_le_add_right hx _
    have ay : d.Y (insert i S) ≤ d.Y (insert i T) := by
      rw [insert_Y h₁, insert_Y h₂]
      exact add_le_add_right hy _
    exact ⟨_, _, .second hT enter' (yl.trans ay), ax, ay, h.advance hq (Or.inl le_rfl)⟩

end Ponds.Pairs.Data
