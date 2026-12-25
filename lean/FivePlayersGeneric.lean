import FivePlayersSubgames
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Remove ties while preserving the failure of every legal profile. The
background is held fixed and is permuted along with resource names. -/

namespace Ponds.Game

open Filter Topology

variable {n : ℕ}

private noncomputable def shifted (f : Fin n → ℝ) (ε : ℝ) (i : Fin n) : ℝ :=
  f i + ε * (i.val : ℝ)

private theorem distinct_near (f : Fin n → ℝ) :
    ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, Function.Injective (shifted f ε) := by
  suffices h : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, ∀ a b, a ≠ b →
      shifted f ε a ≠ shifted f ε b by
    exact h.mono fun _ he _ _ hab => Classical.byContradiction fun hne => he _ _ hne hab
  rw [Filter.eventually_all]
  intro a
  rw [Filter.eventually_all]
  intro b
  by_cases he : f a = f b
  · have hp : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < ε := self_mem_nhdsWithin
    filter_upwards [hp] with ε hε hne heq
    unfold shifted at heq
    rw [he] at heq
    have hc : (a.val : ℝ) = b.val := mul_left_cancel₀ hε.ne' (add_left_cancel heq)
    exact hne (Fin.ext (by exact_mod_cast hc))
  · have hc : ContinuousAt (fun ε => shifted f ε a - shifted f ε b) 0 := by
      unfold shifted
      fun_prop
    have hne := hc.eventually_ne (y := 0) (by simpa [shifted] using sub_ne_zero.mpr he)
    exact (hne.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => sub_ne_zero.mp h

private noncomputable def shiftedGame (g : Game n 3) (ε : ℝ) (hε : 0 < ε) : Game n 3 where
  reward := shifted g.reward ε
  weight i j := shifted (fun k => g.weight k j) ε i
  reward_pos j := add_pos_of_pos_of_nonneg (g.reward_pos j) (mul_nonneg hε.le (Nat.cast_nonneg _))
  weight_pos i j := add_pos_of_pos_of_nonneg (g.weight_pos i j) (mul_nonneg hε.le (Nat.cast_nonneg _))

/-- The same choice of perturbation preserves every strict witness, even
for arbitrary fixed menus and nonnegative backgrounds. -/
theorem exists_distinct_failure (g : Game n 3) (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j)
    (menu : Fin n → Finset (Fin 3)) (hn : ¬ g.HasRestrictedNash bg menu) :
    ∃ game : Game n 3, ¬ game.HasRestrictedNash bg menu ∧ Function.Injective game.reward ∧
      ∀ j, Function.Injective (fun i => game.weight i j) := by
  have fails (s : Fin n → Fin 3) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ hε : 0 < ε,
      ¬ (shiftedGame g ε hε).RestrictedNash bg menu s := by
    by_cases hs : ∀ i, s i ∈ menu i
    · have hcmp : ¬ ∀ i j, j ∈ menu i → j ≠ s i →
          (g.reward j * g.weight i j) * (bg (s i) + g.load s (s i)) ≤
            (g.reward (s i) * g.weight i (s i)) * (bg j + g.load s j + g.weight i j) :=
        fun h => hn ⟨s, (g.restrictedNash_iff_cross bg hb menu s).mpr ⟨hs, h⟩⟩
      push_neg at hcmp
      obtain ⟨i, j, hj, hne, hbetter⟩ := hcmp
      let w (e : ℝ) (k : Fin n) (l : Fin 3) := shifted (fun r => g.weight r l) e k
      let t (e : ℝ) (l : Fin 3) := bg l + ∑ k ∈ Finset.univ.filter (fun k => s k = l), w e k l
      let lhs (e : ℝ) := shifted g.reward e j * w e i j * t e (s i)
      let rhs (e : ℝ) := shifted g.reward e (s i) * w e i (s i) * (t e j + w e i j)
      have hl : ContinuousAt lhs 0 := by dsimp [lhs, t, w, shifted]; fun_prop
      have hr : ContinuousAt rhs 0 := by dsimp [rhs, t, w, shifted]; fun_prop
      have near : ∀ᶠ e in 𝓝 (0 : ℝ), rhs e < lhs e :=
        hr.eventually_lt hl (by simpa [lhs, rhs, t, w, shifted, load] using hbetter)
      filter_upwards [near] with ε hlt hε heq
      have hstay := (((shiftedGame g ε hε).restrictedNash_iff_cross
        bg hb menu s).mp heq).2 i j hj hne
      exact not_le_of_gt hlt hstay
    · exact Eventually.of_forall fun _ _ heq => hs heq.1
  have hall := (Filter.eventually_all.mpr fails).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hp : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < ε := self_mem_nhdsWithin
  have hw : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, ∀ j,
      Function.Injective (shifted (fun k => g.weight k j) ε) :=
    Filter.eventually_all.mpr fun _ => distinct_near _
  obtain ⟨ε, ⟨⟨hε, hno⟩, hr⟩, hd⟩ := (((hp.and hall).and (distinct_near g.reward)).and hw).exists
  exact ⟨shiftedGame g ε hε, fun ⟨s, hs⟩ => hno s hε hs, hr, hd⟩

private def reorder (g : Game n 3) (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin 3)) :
    Game n 3 where
  reward j := g.reward (q j)
  weight i j := g.weight (p i) (q j)
  reward_pos j := g.reward_pos (q j)
  weight_pos i j := g.weight_pos (p i) (q j)

private theorem reorder_failure (g : Game n 3) (bg : Fin 3 → ℝ)
    (hn : ¬ g.HasRestrictedNash bg (fun _ => Finset.univ))
    (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin 3)) :
    ¬ (reorder g p q).HasRestrictedNash (bg ∘ q) (fun _ => Finset.univ) := by
  rintro ⟨s, hs⟩
  let old := fun i => q (s (p.symm i))
  have hl (j : Fin 3) : (reorder g p q).load s j = g.load old (q j) := by
    unfold load
    refine Finset.sum_equiv p ?_ (fun _ _ => rfl)
    intro a
    simp [old, q.injective.eq_iff]
  apply hn
  refine ⟨old, fun _ => Finset.mem_univ _, ?_⟩
  intro i j _ hne
  obtain ⟨i, rfl⟩ := p.surjective i
  obtain ⟨j, rfl⟩ := q.surjective j
  have h := hs.2 i j (Finset.mem_univ _) (fun he => hne (by simp [he, old]))
  simp only [backgroundPayoff, backgroundDeviationPayoff, hl] at h
  simpa [backgroundPayoff, backgroundDeviationPayoff, old, reorder] using h

/-- Order rewards, then order the players by the weight on the best resource. -/
theorem exists_ordered_background_failure (g : Game n 3) (bg : Fin 3 → ℝ)
    (hb : ∀ j, 0 ≤ bg j) (hn : ¬ g.HasRestrictedNash bg (fun _ => Finset.univ)) :
    ∃ (game : Game n 3) (q : Equiv.Perm (Fin 3)),
      ¬ game.HasRestrictedNash (bg ∘ q) (fun _ => Finset.univ) ∧ StrictAnti game.reward ∧
      StrictAnti (fun i => game.weight i 0) ∧ ∀ j, Function.Injective (fun i => game.weight i j) := by
  obtain ⟨game, hno, hr, hw⟩ := g.exists_distinct_failure bg hb _ hn
  let q := Tuple.sort (fun j => -game.reward j)
  let p := Tuple.sort (fun i => -game.weight i (q 0))
  have hpr : Antitone (fun j => game.reward (q j)) :=
    fun _ _ hij => neg_le_neg_iff.mp (Tuple.monotone_sort (fun j => -game.reward j) hij)
  have hpw : Antitone (fun i => game.weight (p i) (q 0)) :=
    fun _ _ hij => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -game.weight i (q 0)) hij)
  exact ⟨reorder game p q, q, reorder_failure game bg hno p q,
    hpr.strictAnti_of_injective (hr.comp q.injective),
    hpw.strictAnti_of_injective ((hw (q 0)).comp p.injective),
    fun j => (hw (q j)).comp p.injective⟩

end Ponds.Game
