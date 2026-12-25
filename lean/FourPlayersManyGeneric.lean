import Model
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Generic positive perturbations for the four-by-four argument in
`experiments/reduce_n1221/four.md`. -/

namespace Ponds.FourPlayersGeneric

open Filter Topology
open scoped BigOperators

private noncomputable def shiftRewards (g : Game 4 4) (ε : ℝ) (j : Fin 4) : ℝ :=
  g.reward j + ε * (j.val : ℝ)

private noncomputable def shiftWeights (g : Game 4 4) (ε : ℝ) (i j : Fin 4) : ℝ :=
  g.weight i j + ε * (i.val : ℝ)

noncomputable def perturb (g : Game 4 4) (ε : ℝ) (hε : 0 ≤ ε) : Game 4 4 where
  reward := shiftRewards g ε
  weight := shiftWeights g ε
  reward_pos j := add_pos_of_pos_of_nonneg (g.reward_pos j) (mul_nonneg hε (Nat.cast_nonneg _))
  weight_pos i j := add_pos_of_pos_of_nonneg (g.weight_pos i j) (mul_nonneg hε (Nat.cast_nonneg _))

private def rawLoad (w : Fin 4 → Fin 4 → ℝ) (s : Fin 4 → Fin 4) (j : Fin 4) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => s a = j), w a j

private noncomputable def deviationMargin (r : Fin 4 → ℝ) (w : Fin 4 → Fin 4 → ℝ)
    (s : Fin 4 → Fin 4) (i k : Fin 4) : ℝ :=
  (r k * w i k) * rawLoad w s (s i) -
    (r (s i) * w i (s i)) * (rawLoad w s k + w i k)

private theorem deviation_margin_iff (g : Game 4 4) (s : Fin 4 → Fin 4) (i k : Fin 4) :
    0 < deviationMargin g.reward g.weight s i k ↔ g.payoff s i < g.deviationPayoff s i k := by
  unfold deviationMargin
  rw [sub_pos]
  exact (div_lt_div_iff₀ (g.load_pos_of_choice s i) (g.destination_pos s i k)).symm

private theorem eventually_pairwise_shifted (r : Fin 4 → ℝ) :
    ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ),
      ∀ a b : Fin 4, a ≠ b → r a + ε * (a.val : ℝ) ≠ r b + ε * (b.val : ℝ) := by
  rw [Filter.eventually_all]
  intro a
  rw [Filter.eventually_all]
  intro b
  by_cases hab : a = b
  · exact Filter.Eventually.of_forall fun _ h => (h hab).elim
  · have hcast : (a.val : ℝ) ≠ (b.val : ℝ) := fun h => hab (Fin.ext (by exact_mod_cast h))
    rcases lt_trichotomy (r a) (r b) with hlt | heq | hgt
    · have hca : ContinuousAt (fun e : ℝ => r a + e * (a.val : ℝ)) 0 := by fun_prop
      have hcb : ContinuousAt (fun e : ℝ => r b + e * (b.val : ℝ)) 0 := by fun_prop
      have hev := hca.eventually_lt hcb (by simpa using hlt)
      exact (hev.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h.ne
    · have hpos : ∀ᶠ e in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), 0 < e := self_mem_nhdsWithin
      filter_upwards [hpos] with e hε _ h
      rw [heq] at h
      exact hcast (mul_left_cancel₀ hε.ne' (add_left_cancel h))
    · have hca : ContinuousAt (fun e : ℝ => r a + e * (a.val : ℝ)) 0 := by fun_prop
      have hcb : ContinuousAt (fun e : ℝ => r b + e * (b.val : ℝ)) 0 := by fun_prop
      have hev := hcb.eventually_lt hca (by simpa using hgt)
      exact (hev.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h.ne'

/-- Every four-by-four game without equilibrium admits arbitrarily small positive
perturbations that still have no equilibrium and have no ties in rewards or a weight column. -/
theorem eventually_perturbed_noNash_distinct (g : Game 4 4) (hg : ¬g.HasNash) :
    ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), ∃ hε : 0 ≤ ε,
      let g' := perturb g ε hε
      ¬g'.HasNash ∧ Function.Injective g'.reward ∧ ∀ j, Function.Injective (fun i => g'.weight i j) := by
  classical
  have hprior := g.noNash_iff_strict_deviations.mp hg
  choose mover target hmove using hprior
  have hmoves : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s,
      0 < deviationMargin (shiftRewards g ε) (shiftWeights g ε) s (mover s) (target s) := by
    rw [Filter.eventually_all]
    intro s
    have hbase := (deviation_margin_iff g s (mover s) (target s)).2 (hmove s).2
    have hc : ContinuousAt (fun ε => deviationMargin (shiftRewards g ε) (shiftWeights g ε)
        s (mover s) (target s)) 0 := by
      unfold deviationMargin shiftRewards shiftWeights rawLoad
      fun_prop
    have hconst : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 := continuousAt_const
    exact hconst.eventually_lt hc (by simpa [deviationMargin, shiftRewards, shiftWeights, rawLoad] using hbase)
  have hw : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), ∀ j : Fin 4, ∀ a b : Fin 4,
      a ≠ b → g.weight a j + ε * (a.val : ℝ) ≠ g.weight b j + ε * (b.val : ℝ) := by
    rw [Filter.eventually_all]
    exact fun j => eventually_pairwise_shifted (fun i => g.weight i j)
  have hpos : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, hmoves.filter_mono nhdsWithin_le_nhds, eventually_pairwise_shifted g.reward, hw]
    with ε hε hstrict hreward hweight
  refine ⟨hε.le, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply (Game.noNash_iff_strict_deviations _).2
    intro s
    exact ⟨mover s, target s, (hmove s).1, (deviation_margin_iff _ _ _ _).1 (hstrict s)⟩
  · intro a b hab
    by_contra hne
    exact hreward a b hne hab
  · intro j a b hab
    by_contra hne
    exact hweight j a b hne hab

private theorem exists_decreasing_permutation (r : Fin 4 → ℝ) (hr : Function.Injective r) :
    ∃ p : Equiv.Perm (Fin 4), StrictAnti (fun i => r (p i)) := by
  classical
  let values := Finset.univ.image (fun i : Fin 4 => -(r i))
  have hcard : values.card = 4 := by
    unfold values
    rw [Finset.card_image_of_injective _ (fun _ _ h => hr (neg_injective h))]
    simp
  let fromIndex : Fin 4 ≃o ↥values := values.orderIsoOfFin hcard
  let toValue : Fin 4 → ↥values := fun i => ⟨-(r i), Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩
  have hbij : Function.Bijective toValue := by
    constructor
    · intro a b hab
      exact hr (neg_injective (congrArg (fun x : ↥values => x.val) hab))
    · intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective toValue hbij
  let p := fromIndex.toEquiv.trans e.symm
  have hvalue (i : Fin 4) : (fromIndex i : ℝ) = -(r (p i)) := by
    change (fromIndex i : ℝ) = (e (e.symm (fromIndex i)) : ℝ)
    rw [e.apply_symm_apply]
  refine ⟨p, ?_⟩
  intro a b hab
  have hlt : (fromIndex a : ℝ) < (fromIndex b : ℝ) := fromIndex.strictMono hab
  rw [hvalue a, hvalue b] at hlt
  exact neg_lt_neg_iff.mp hlt

def relabel (g : Game 4 4) (p q : Equiv.Perm (Fin 4)) : Game 4 4 where
  reward j := g.reward (q j)
  weight i j := g.weight (p i) (q j)
  reward_pos j := g.reward_pos (q j)
  weight_pos i j := g.weight_pos (p i) (q j)

private def originalProfile (p q : Equiv.Perm (Fin 4)) (s : Fin 4 → Fin 4) (a : Fin 4) : Fin 4 :=
  q (s (p.symm a))

private theorem relabel_load (g : Game 4 4) (p q : Equiv.Perm (Fin 4))
    (s : Fin 4 → Fin 4) (j : Fin 4) :
    (relabel g p q).load s j = g.load (originalProfile p q s) (q j) := by
  unfold Game.load
  apply Finset.sum_equiv p
  · intro a
    simp [originalProfile, q.injective.eq_iff]
  · intro a _
    rfl

private theorem relabel_payoff (g : Game 4 4) (p q : Equiv.Perm (Fin 4))
    (s : Fin 4 → Fin 4) (i : Fin 4) :
    (relabel g p q).payoff s i = g.payoff (originalProfile p q s) (p i) := by
  unfold Game.payoff
  have hi : originalProfile p q s (p i) = q (s i) := by simp [originalProfile]
  rw [hi, relabel_load]
  rfl

private theorem relabel_deviation (g : Game 4 4) (p q : Equiv.Perm (Fin 4))
    (s : Fin 4 → Fin 4) (i j : Fin 4) :
    (relabel g p q).deviationPayoff s i j = g.deviationPayoff (originalProfile p q s) (p i) (q j) := by
  unfold Game.deviationPayoff
  rw [relabel_load]
  rfl

theorem relabel_noNash (g : Game 4 4) (p q : Equiv.Perm (Fin 4)) (hg : ¬g.HasNash) :
    ¬(relabel g p q).HasNash := by
  intro ⟨s, hs⟩
  apply hg
  refine ⟨originalProfile p q s, ?_⟩
  intro i j hij
  obtain ⟨i, rfl⟩ := p.surjective i
  obtain ⟨j, rfl⟩ := q.surjective j
  rw [← relabel_payoff, ← relabel_deviation]
  exact hs i j (fun h => hij (by simpa [originalProfile] using congrArg (fun a => q a) h))

/-- The strict reward order, the strict weight order in column zero and distinct
weights in each column can all be assumed when looking for a four-by-four counterexample. -/
theorem exists_ordered_distinct_noNash (g : Game 4 4) (hg : ¬g.HasNash) :
    ∃ g' : Game 4 4, ¬g'.HasNash ∧ (∀ j, Function.Injective (fun i => g'.weight i j)) ∧
      StrictAnti g'.reward ∧ StrictAnti (fun i => g'.weight i 0) := by
  obtain ⟨ε, hε, hno, hr, hw⟩ := (eventually_perturbed_noNash_distinct g hg).exists
  let shifted := perturb g ε hε
  obtain ⟨q, hq⟩ := exists_decreasing_permutation shifted.reward hr
  obtain ⟨p, hp⟩ := exists_decreasing_permutation (fun i => shifted.weight i (q 0)) (hw (q 0))
  exact ⟨relabel shifted p q, relabel_noNash shifted p q hno,
    (fun j => (hw (q j)).comp p.injective), hq, hp⟩

end Ponds.FourPlayersGeneric
