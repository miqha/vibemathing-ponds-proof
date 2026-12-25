import PairModes

/-! Discrete induction for the two-resource rule and the three binary groups. -/

namespace Ponds.Pairs.Data

open Finset

variable {n : ℕ} {d : Data n} {G S : Finset (Fin n)} {t p u q W : ℝ} {i : Fin n}

theorem Gap.outside (g : d.Gap G t p S) (hp : 0 ≤ p) (inside : d.Inside G t p i) : False := by
  by_cases hi : i ∈ S
  · have sub : d.after G i ⊆ S := by
      intro k hk
      obtain ⟨hkg, hle⟩ := (d.mem_after inside.mem).mp hk
      exact Classical.byContradiction fun hn => not_lt_of_ge hle (g.ordered i hi k hkg hn)
    exact not_lt_of_ge ((d.H_mono hp sub (d.ratio_pos i) le_rfl).trans (g.low i hi)) inside.right
  · have sub : S ⊆ d.before G i :=
      fun k hk => mem_filter.mpr ⟨g.sub hk, g.ordered k hk i inside.mem hi⟩
    exact not_lt_of_ge ((g.high i inside.mem hi).trans (d.H_mono hp sub (d.ratio_pos i) le_rfl))
      inside.left

/-- Only one open player interval can contain the current point. -/
private def Admissible (sub : ∀ i ∈ G, d.Plan (G.erase i))
    (t p : ℝ) (S : Finset (Fin n)) (W : ℝ) : Prop :=
  d.Bounds G t p S W ∧ ∀ i, ∀ h : d.Inside G t p i, Mode (sub i h.mem) t p S W

private theorem from_inside (sub : ∀ i ∈ G, d.Plan (G.erase i))
    (h : d.Inside G t p i) (ht : d.r * d.X G ≤ t) (hp : 0 ≤ p)
    (m : Mode (sub i h.mem) t p S W) : Admissible sub t p S W := by
  refine ⟨m.bounds h ht hp, fun k hk => ?_⟩
  obtain rfl := h.unique hk hp
  exact m

private theorem from_gap (sub : ∀ i ∈ G, d.Plan (G.erase i)) (g : d.Gap G t p S)
    (ht : d.r * d.X G ≤ t) (hp : 0 ≤ p) : Admissible sub t p S (d.X S) :=
  ⟨g.bounds ht hp, fun _ h => (g.outside hp h).elim⟩

private theorem next_inside (sub : ∀ i ∈ G, d.Plan (G.erase i))
    (prev : Admissible sub t p S W) (h : d.Inside G u q i)
    (htu : t ≤ u) (hqp : q ≤ p) (hq : 0 ≤ q) :
    ∃ T V, Admissible sub u q T V ∧ d.X S ≤ d.X T ∧ d.Y S ≤ d.Y T ∧ d.Advance G S W u q V := by
  have hu := prev.1.valid.trans htu
  rcases le_or_gt t (d.H (d.before G i) (d.ratio i) p) with hl | hl
  · -- Entering this interval for the first time.
    obtain ⟨x, y⟩ := prev.1.right (d.before_cut G i) hl
    obtain ⟨T, V, m, _⟩ := inside_start (sub i h.mem) h hu hq
    have result := from_inside sub h hu hq m
    obtain ⟨x', y', cap⟩ := result.1.left (d.before_cut G i) h.left.le
    refine ⟨_, _, result, x.trans x', y.trans y', h.advance hq (Or.inr ?_)⟩
    exact cap.trans (le_add_of_nonneg_right (mul_nonneg d.rpos.le (sub_nonneg.mpr x)))
  · -- Both endpoints lie in the same interval.
    have old : d.Inside G t p i :=
      ⟨h.mem, hl, (htu.trans_lt h.right).trans_le (d.H_p (d.ratio_pos i) hqp)⟩
    obtain ⟨T, V, m, hx, hy, advance⟩ := (prev.2 i old).step old h hu htu hqp hq
    exact ⟨_, _, from_inside sub h hu hq m, hx, hy, advance⟩

private noncomputable def assemble (sub : ∀ i ∈ G, d.Plan (G.erase i)) : d.Plan G where
  good := Admissible sub
  sound h := h.1
  start t p ht hp := by
    rcases locate d G t hp with ⟨i, h⟩ | ⟨S, g⟩
    · obtain ⟨S, W, m, hf⟩ := inside_start (sub i h.mem) h ht hp
      exact ⟨S, W, from_inside sub h ht hp m, hf⟩
    · exact ⟨S, _, from_gap sub g ht hp, g.fresh ht hp⟩
  step := by
    intro t p S W u q prev htu hqp hq
    rcases locate d G u hq with ⟨i, h⟩ | ⟨T, g⟩
    · exact next_inside sub prev h htu hqp hq
    · exact ⟨T, _, from_gap sub g (prev.1.valid.trans htu) hq, g.later hq prev.1 htu hqp⟩

theorem plan_exists (d : Data n) (G : Finset (Fin n)) : Nonempty (d.Plan G) := by
  induction G using Finset.strongInductionOn with
  | _ G ih => exact ⟨assemble fun i hi => Classical.choice (ih (G.erase i) (erase_ssubset hi))⟩

/-- The extra real upper bound can be forgotten when selecting actual outputs.
Any admissible output has an extension for every next pair of loads. -/
noncomputable def Plan.rule (R : d.Plan G) : d.Rule G where
  good t p S := ∃ W, R.good t p S W
  start t p ht hp := by
    obtain ⟨S, W, good, _⟩ := R.start t p ht hp
    exact ⟨S, W, good⟩
  sound := by
    rintro _ _ _ ⟨W, good⟩
    exact (R.sound good).stable
  step := by
    rintro _ _ _ _ _ ⟨W, good⟩ htu hqp hq
    obtain ⟨T, V, result, hx, hy, _⟩ := R.step good htu hqp hq
    exact ⟨T, ⟨V, result⟩, hx, hy⟩

end Ponds.Pairs.Data

namespace Ponds

theorem pairSelection (n : ℕ) : Pairs.PairSelection n :=
  fun d G => ⟨(Classical.choice (d.plan_exists G)).rule⟩

theorem pairMenus (n : ℕ) (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j) :
    Menus.BinaryBase n bg :=
  Pairs.binary_of_selection (pairSelection n) hb

/-- Arbitrary nonempty menus of size at most two, with any nonnegative background. -/
theorem binaryMenus {n : ℕ} (g : Game n 3) (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j)
    (M : Menus.Menu n) (hm : ∀ i, (M i).Nonempty) (hsize : ∀ i, (M i).card ≤ 2) :
    g.HasRestrictedNash bg M := by
  induction n generalizing bg with
  | zero =>
    exact pairMenus 0 bg hb g M (fun i => Fin.elim0 i)
  | succ n ih =>
    by_cases h : ∀ i, (M i).card = 2
    · exact pairMenus _ bg hb g M h
    push_neg at h
    obtain ⟨i, hi⟩ := h
    have hcard : (M i).card = 1 := by
      have := Finset.card_pos.mpr (hm i)
      have := hsize i
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have pinned := (g.hasRestrictedNash_pin_iff bg M i a).mpr
      (ih _ _ (g.pinBackground_nonneg bg hb i a) _ (fun k => hm (i.succAbove k))
        (fun k => hsize (i.succAbove k)))
    rwa [← ha, Function.update_eq_self] at pinned

end Ponds
