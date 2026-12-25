import FivePlayersGeneric

/-!
The perturbation in negative1215/four.md, negative1215/five.md and
easy5_1221/details.md. A small change of just one entry breaks any specified
tie. Finiteness lets us keep all strict profile witnesses and avoid all ties
simultaneously. Menus and the background are fixed throughout.
-/

namespace Ponds.Game

open Filter Topology Finset

variable {n : ℕ}

noncomputable def mass (g : Game n 3) (j : Fin 3) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, g.weight i j

/-- Conditions needed for the signs of the logarithmic comparisons. -/
structure GeneralPosition (g : Game n 3) (bg : Fin 3 → ℝ) : Prop where
  rewards : Function.Injective g.reward
  halves : ∀ j k, j ≠ k → 2 * g.reward j ≠ g.reward k
  sums : ∀ j, Function.Injective (g.mass j)
  ratios : ∀ i j k S T, j ≠ k → i ∉ S → i ∉ T → S.Nonempty → T.Nonempty →
    g.weight i j * g.mass k T ≠ g.weight i k * g.mass j S
  payoffs : ∀ s i j, j ≠ s i →
    g.backgroundPayoff bg s i ≠ g.backgroundDeviationPayoff bg s i j

theorem GeneralPosition.weights {g : Game n 3} {bg : Fin 3 → ℝ}
    (h : g.GeneralPosition bg) (j : Fin 3) : Function.Injective (fun i => g.weight i j) := by
  intro i k he
  have hs : ({i} : Finset (Fin n)) = {k} := h.sums j (by simpa [mass] using he)
  simpa using hs

namespace Perturbation

/-- The extra row is the vector of rewards. -/
private noncomputable def bump (g : Game n 3) (a : Option (Fin n)) (b : Fin 3) (e : ℝ) :
    Game n 3 where
  reward j := g.reward j + if a = none ∧ j = b then |e| else 0
  weight i j := g.weight i j + if a = some i ∧ j = b then |e| else 0
  reward_pos j := add_pos_of_pos_of_nonneg (g.reward_pos j) (by split <;> positivity)
  weight_pos i j := add_pos_of_pos_of_nonneg (g.weight_pos i j) (by split <;> positivity)

@[simp] private theorem bump_zero (g : Game n 3) (a b) : bump g a b 0 = g := by
  simp [bump]

private theorem reward_cont (g : Game n 3) (a b j) :
    Continuous (fun e => (bump g a b e).reward j) := by
  by_cases h : a = none ∧ j = b <;> simp [bump, h] <;> fun_prop

private theorem weight_cont (g : Game n 3) (a b i j) :
    Continuous (fun e => (bump g a b e).weight i j) := by
  by_cases h : a = some i ∧ j = b <;> simp [bump, h] <;> fun_prop

private theorem mass_cont (g : Game n 3) (a b j S) :
    Continuous (fun e => (bump g a b e).mass j S) :=
  continuous_finset_sum _ (fun i _ => weight_cont g a b i j)

private theorem load_cont (g : Game n 3) (a b s j) :
    Continuous (fun e => (bump g a b e).load s j) :=
  mass_cont g a b j _

private def Stable (P : Game n 3 → Prop) : Prop :=
  ∀ g, P g → ∀ a b, ∀ᶠ e in 𝓝 (0 : ℝ), P (bump g a b e)

private theorem Stable.and {P Q : Game n 3 → Prop} (hp : Stable P) (hq : Stable Q) :
    Stable (fun g => P g ∧ Q g) :=
  fun g h a b => (hp g h.1 a b).and (hq g h.2 a b)

private structure Generic (P : Game n 3 → Prop) : Prop where
  stable : Stable P
  obtain : ∀ U, Stable U → (∃ g, U g) → ∃ g, U g ∧ P g

private theorem generic_true : Generic (fun _ : Game n 3 => True) :=
  ⟨fun _ _ _ _ => Eventually.of_forall fun _ => trivial,
   fun _ _ h => h.imp fun _ hu => ⟨hu, trivial⟩⟩

private theorem generic_all {ι : Type} [Fintype ι] {P : ι → Game n 3 → Prop}
    (hp : ∀ i, Generic (P i)) : Generic (fun g => ∀ i, P i g) := by
  classical
  constructor
  · intro g h a b
    exact eventually_all.mpr fun i => (hp i).stable g (h i) a b
  intro U hu hU
  suffices h : ∀ t : Finset ι, ∃ g, U g ∧ ∀ i ∈ t, P i g by
    simpa using h univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa
  | @insert i t _ ih =>
    have keep : Stable (fun g => ∀ k ∈ t, P k g) := by
      intro g h a b
      exact eventually_all.mpr fun k => eventually_all.mpr fun hk =>
        (hp k).stable g (h k hk) a b
    obtain ⟨g, ⟨hg, ht⟩, hi⟩ := (hp i).obtain _ (hu.and keep) ih
    exact ⟨g, hg, by simpa using And.intro hi ht⟩

private theorem generic_imp {q : Prop} {P : Game n 3 → Prop} (h : q → Generic P) :
    Generic (fun g => q → P g) := by
  by_cases hq : q
  · simpa [hq] using h hq
  · simpa [hq] using (generic_true (n := n))

private theorem generic_ne {f t : Game n 3 → ℝ}
    (cf : ∀ g a b, Continuous (fun e => f (bump g a b e)))
    (ct : ∀ g a b, Continuous (fun e => t (bump g a b e)))
    (escape : ∀ g, f g = t g → ∃ a b, ∀ e : ℝ, 0 < e →
      f (bump g a b e) ≠ t (bump g a b e)) :
    Generic (fun g => f g ≠ t g) := by
  constructor
  · intro g h a b
    have hc := ((cf g a b).sub (ct g a b)).continuousAt (x := 0)
    exact (hc.eventually_ne (y := 0) (by simpa using sub_ne_zero.mpr h)).mono
      fun _ he => sub_ne_zero.mp he
  · rintro U hu ⟨g, h⟩
    by_cases he : f g = t g
    · obtain ⟨a, b, good⟩ := escape g he
      have hp : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
      obtain ⟨e, he, hU⟩ := (hp.and ((hu g h a b).filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨_, hU, good e he⟩
    · exact ⟨g, h, he⟩

private theorem generic_prize (c : ℝ) (hc : 0 < c) (j k : Fin 3) (hne : j ≠ k) :
    Generic (fun g : Game n 3 => c * g.reward j ≠ g.reward k) := by
  apply generic_ne (fun g a b => continuous_const.mul (reward_cont g a b j))
    (fun g a b => reward_cont g a b k)
  intro g h
  refine ⟨none, j, fun e he => ?_⟩
  simp only [bump, hne.symm, and_false, if_false, true_and, if_true, add_zero, abs_of_pos he]
  exact ne_of_gt (by linarith only [h, mul_pos hc he])

private theorem bump_mass (g : Game n 3) (i : Fin n) (j k : Fin 3) (e : ℝ)
    (S : Finset (Fin n)) :
    (bump g (some i) j e).mass k S = g.mass k S + if i ∈ S ∧ k = j then |e| else 0 := by
  simp only [mass, bump, Option.some.injEq, sum_add_distrib]
  by_cases hk : k = j
  · simp [hk]
  · simp [hk]

private theorem generic_sum (j : Fin 3) (S T : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ S) (ht : i ∉ T) : Generic (fun g : Game n 3 => g.mass j S ≠ g.mass j T) := by
  apply generic_ne (fun g a b => mass_cont g a b j S) (fun g a b => mass_cont g a b j T)
  intro g h
  refine ⟨some i, j, fun e he => ?_⟩
  simp [bump_mass, h, hi, ht, he.ne']

private theorem generic_ratio (i : Fin n) (j k : Fin 3) (S T : Finset (Fin n))
    (hne : j ≠ k) (hi : i ∉ S) (ht : T.Nonempty) :
    Generic (fun g : Game n 3 => g.weight i j * g.mass k T ≠ g.weight i k * g.mass j S) := by
  apply generic_ne (fun g a b => (weight_cont g a b i j).mul (mass_cont g a b k T))
    (fun g a b => (weight_cont g a b i k).mul (mass_cont g a b j S))
  intro g h
  have hp : 0 < g.mass k T := sum_pos (fun l _ => g.weight_pos l k) ht
  refine ⟨some i, j, fun e he => ?_⟩
  rw [bump_mass, bump_mass]
  simp only [bump, hi, hne.symm, and_false, false_and, if_false, true_and, if_true,
    add_zero, abs_of_pos he]
  exact ne_of_gt (by linarith only [h, mul_pos he hp])

private theorem payoff_cont (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j) (g : Game n 3) (a b s i) :
    Continuous (fun e => (bump g a b e).backgroundPayoff bg s i) :=
  ((reward_cont g a b (s i)).mul (weight_cont g a b i (s i))).div
    (continuous_const.add (load_cont g a b s (s i)))
    fun e => (add_pos_of_nonneg_of_pos (hb (s i))
      ((bump g a b e).load_pos_of_choice s i)).ne'

private theorem deviation_cont (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j)
    (g : Game n 3) (a b s i j) :
    Continuous (fun e => (bump g a b e).backgroundDeviationPayoff bg s i j) :=
  ((reward_cont g a b j).mul (weight_cont g a b i j)).div
    ((continuous_const.add (load_cont g a b s j)).add (weight_cont g a b i j))
    fun e => (add_pos_of_nonneg_of_pos (add_nonneg (hb j) ((bump g a b e).load_nonneg s j))
      ((bump g a b e).weight_pos i j)).ne'

private theorem generic_payoff (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j)
    (s : Fin n → Fin 3) (i : Fin n) (j : Fin 3) (hne : j ≠ s i) :
    Generic (fun g : Game n 3 => g.backgroundPayoff bg s i ≠
      g.backgroundDeviationPayoff bg s i j) := by
  apply generic_ne (fun g a b => payoff_cont bg hb g a b s i)
    (fun g a b => deviation_cont bg hb g a b s i j)
  intro g h
  refine ⟨none, j, fun e he => ?_⟩
  have hd := add_pos_of_nonneg_of_pos (add_nonneg (hb j) (g.load_nonneg s j)) (g.weight_pos i j)
  have heq : (bump g none j e).load s = g.load s := by funext l; simp [load, bump]
  unfold backgroundPayoff backgroundDeviationPayoff
  rw [heq]
  simp only [bump, hne.symm, and_false, if_false, true_and, if_true, add_zero, abs_of_pos he,
    reduceCtorEq, false_and]
  exact ne_of_lt (h.trans_lt (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ he) (g.weight_pos i j)) hd))

private theorem no_nash_stable (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j)
    (menu : Fin n → Finset (Fin 3)) :
    Stable (fun g : Game n 3 => ¬ g.HasRestrictedNash bg menu) := by
  intro g hn a b
  simp only [HasRestrictedNash, not_exists] at hn ⊢
  rw [Filter.eventually_all]
  intro s
  by_cases hs : ∀ i, s i ∈ menu i
  · have hm : ¬ ∀ i j, j ∈ menu i → j ≠ s i →
        g.backgroundDeviationPayoff bg s i j ≤ g.backgroundPayoff bg s i :=
      fun h => hn s ⟨hs, h⟩
    push_neg at hm
    obtain ⟨i, j, hj, hne, hbetter⟩ := hm
    have near := ((payoff_cont bg hb g a b s i).continuousAt (x := 0)).eventually_lt
      (deviation_cont bg hb g a b s i j).continuousAt
      (by simpa using hbetter)
    exact near.mono fun _ h hstay => not_le_of_gt h (hstay.2 i j hj hne)
  · exact Eventually.of_forall fun _ h => hs h.1

private theorem position (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j) :
    ∀ U : Game n 3 → Prop, Stable U → (∃ g, U g) → ∃ g, U g ∧ g.GeneralPosition bg := by
  intro U hu hex
  have prizes : Generic (fun g : Game n 3 => ∀ j k, j ≠ k → g.reward j ≠ g.reward k) := by
    refine generic_all fun j => generic_all fun k => generic_imp fun h => ?_
    simpa using (generic_prize (n := n) 1 one_pos j k h)
  have halves : Generic (fun g : Game n 3 => ∀ j k, j ≠ k → 2 * g.reward j ≠ g.reward k) :=
    generic_all fun j => generic_all fun k => generic_imp (generic_prize 2 two_pos j k)
  have sums : Generic (fun g : Game n 3 => ∀ j S T i, i ∈ S → i ∉ T → g.mass j S ≠ g.mass j T) :=
    generic_all fun j => generic_all fun S => generic_all fun T => generic_all fun i =>
      generic_imp fun hi => generic_imp (generic_sum j S T i hi)
  have ratios : Generic (fun g : Game n 3 => ∀ i j k S T, j ≠ k → i ∉ S → T.Nonempty →
      g.weight i j * g.mass k T ≠ g.weight i k * g.mass j S) :=
    generic_all fun i => generic_all fun j => generic_all fun k =>
      generic_all fun S => generic_all fun T => generic_imp fun hne =>
        generic_imp fun hi => generic_imp (generic_ratio i j k S T hne hi)
  have payoffs : Generic (fun g : Game n 3 => ∀ s i j, j ≠ s i →
      g.backgroundPayoff bg s i ≠ g.backgroundDeviationPayoff bg s i j) :=
    generic_all fun s => generic_all fun i => generic_all fun j =>
      generic_imp (generic_payoff bg hb s i j)
  have h₁ := prizes.obtain _ hu hex
  have h₂ := halves.obtain _ (hu.and prizes.stable) h₁
  have h₃ := sums.obtain _ ((hu.and prizes.stable).and halves.stable) h₂
  have h₄ := ratios.obtain _ (((hu.and prizes.stable).and halves.stable).and sums.stable) h₃
  obtain ⟨g, ⟨⟨⟨⟨hU, hr⟩, hh⟩, hs⟩, hd⟩, hp⟩ :=
    payoffs.obtain _ ((((hu.and prizes.stable).and halves.stable).and sums.stable).and
      ratios.stable) h₄
  refine ⟨g, hU, fun j k he => Classical.byContradiction fun hne => hr j k hne he, hh, ?_,
    fun i j k S T hne hi _ _ ht => hd i j k S T hne hi ht, hp⟩
  intro j S T h
  ext i
  exact ⟨fun hi => Classical.byContradiction fun ht => hs j S T i hi ht h,
    fun ht => Classical.byContradiction fun hi => hs j T S i ht hi h.symm⟩

private theorem ordered_stable : Stable (fun g : Game n 3 =>
    StrictAnti g.reward ∧ StrictAnti (fun i => g.weight i 0)) := by
  intro g h a b
  have rewards : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ j k, j < k →
      (bump g a b e).reward k < (bump g a b e).reward j := by
    refine Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun k =>
      Filter.eventually_all.mpr fun hjk => ?_
    exact (reward_cont g a b k).continuousAt.eventually_lt
      (reward_cont g a b j).continuousAt (by simpa using h.1 hjk)
  have weights : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i k, i < k →
      (bump g a b e).weight k 0 < (bump g a b e).weight i 0 := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun k =>
      Filter.eventually_all.mpr fun hik => ?_
    exact (weight_cont g a b k 0).continuousAt.eventually_lt
      (weight_cont g a b i 0).continuousAt (by simpa using h.2 hik)
  exact (rewards.and weights).mono fun _ he =>
    ⟨fun _ _ => he.1 _ _, fun _ _ => he.2 _ _⟩

end Perturbation

open Perturbation

theorem exists_general_failure (g : Game n 3) (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j)
    (menu : Fin n → Finset (Fin 3)) (hn : ¬ g.HasRestrictedNash bg menu) :
    ∃ game : Game n 3, ¬ game.HasRestrictedNash bg menu ∧ game.GeneralPosition bg :=
  position bg hb _ (no_nash_stable bg hb menu) ⟨g, hn⟩

theorem exists_general_ordered_failure (g : Game n 3) (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j)
    (hn : ¬ g.HasRestrictedNash bg (fun _ => univ))
    (hr : StrictAnti g.reward) (hw : StrictAnti (fun i => g.weight i 0)) :
    ∃ game : Game n 3, (¬ game.HasRestrictedNash bg (fun _ => univ) ∧
      StrictAnti game.reward ∧ StrictAnti (fun i => game.weight i 0)) ∧ game.GeneralPosition bg :=
  position bg hb _ ((no_nash_stable bg hb _).and ordered_stable) ⟨g, hn, hr, hw⟩

theorem GeneralPosition.strict_stay {g : Game n 3} {bg : Fin 3 → ℝ}
    (hp : g.GeneralPosition bg) {menu : Fin n → Finset (Fin 3)} {s : Fin n → Fin 3}
    (hs : g.RestrictedNash bg menu s) (i j) (hj : j ∈ menu i) (hne : j ≠ s i) :
    g.backgroundDeviationPayoff bg s i j < g.backgroundPayoff bg s i :=
  lt_of_le_of_ne (hs.2 i j hj hne) (hp.payoffs s i j hne).symm

theorem GeneralPosition.ratio_ne {g : Game n 3} {bg : Fin 3 → ℝ}
    (hp : g.GeneralPosition bg) {i : Fin n} {j k : Fin 3} {S T : Finset (Fin n)}
    (hne : j ≠ k) (hs : i ∉ S) (ht : i ∉ T) (hS : S.Nonempty) (hT : T.Nonempty) :
    g.weight i j / g.mass j S ≠ g.weight i k / g.mass k T := by
  have posS : 0 < g.mass j S := sum_pos (fun l _ => g.weight_pos l j) hS
  have posT : 0 < g.mass k T := sum_pos (fun l _ => g.weight_pos l k) hT
  exact fun h => hp.ratios i j k S T hne hs ht hS hT ((div_eq_div_iff posS.ne' posT.ne').mp h)

/-- In the original zero-background game two different alternative destinations
are compared by first moving the player to one of them. -/
theorem GeneralPosition.targets_ne {g : Game n 3}
    (hp : g.GeneralPosition (fun _ => 0)) {s : Fin n → Fin 3} {i j k}
    (hj : j ≠ s i) (hk : k ≠ s i) (hne : j ≠ k) :
    g.deviationPayoff s i j ≠ g.deviationPayoff s i k := by
  have hu : g.load (Function.update s i j) k = g.load s k := by
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t
    by_cases ht : t = i
    · simp [ht, hne, hk.symm]
    · simp [Function.update_of_ne ht]
  have h := hp.payoffs (Function.update s i j) i k (by simpa using hne.symm)
  rw [← g.payoff_update s i j hj]
  simpa [backgroundPayoff, backgroundDeviationPayoff, payoff, deviationPayoff, hu] using h

end Ponds.Game
