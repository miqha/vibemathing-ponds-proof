import FivePlayersSubgames
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real

/-!
The limit reduction for the three-player subgame in
`experiments/negative1215/all_five.md`. A single positive parameter shifts
all backgrounds by `ε` and gives formerly forbidden actions weight `ε ^ 2`.
-/

namespace Ponds.Game

open Filter
open scoped BigOperators Topology

variable {n m : ℕ}

private def perturbedWeight (g : Game n m) (menu : Fin n → Finset (Fin m))
    (ε : ℝ) (i : Fin n) (j : Fin m) : ℝ :=
  if j ∈ menu i then g.weight i j else ε ^ 2

private def completeMenus (g : Game n m) (menu : Fin n → Finset (Fin m))
    (ε : ℝ) (hε : 0 < ε) : Game n m where
  reward := g.reward
  weight := perturbedWeight g menu ε
  reward_pos := g.reward_pos
  weight_pos i j := by
    by_cases hj : j ∈ menu i
    · simpa only [perturbedWeight, if_pos hj] using g.weight_pos i j
    · simpa only [perturbedWeight, if_neg hj] using pow_pos hε 2

private theorem completeMenus_load_eq (g : Game n m) (menu : Fin n → Finset (Fin m))
    (ε : ℝ) (hε : 0 < ε) (s : Fin n → Fin m) (hs : ∀ i, s i ∈ menu i) (j : Fin m) :
    (completeMenus g menu ε hε).load s j = g.load s j := by
  apply Finset.sum_congr rfl
  intro i hi
  have hij := (Finset.mem_filter.mp hi).2
  simp [completeMenus, perturbedWeight, ← hij, hs i]

private theorem continuous_perturbedLoad (g : Game n m) (menu : Fin n → Finset (Fin m))
    (s : Fin n → Fin m) (j : Fin m) :
    Continuous (fun ε : ℝ => ∑ i ∈ Finset.univ.filter (fun i => s i = j),
      perturbedWeight g menu ε i j) := by
  apply continuous_finset_sum
  intro i _
  by_cases hj : j ∈ menu i
  · simpa only [perturbedWeight, if_pos hj] using
      (continuous_const : Continuous (fun _ : ℝ => g.weight i j))
  · simpa only [perturbedWeight, if_neg hj] using (continuous_id.pow 2 : Continuous
      (fun x : ℝ => x ^ 2))

/-- Existence for complete menus with positive backgrounds implies existence
for nonempty menus with nonnegative backgrounds, at the same numbers of players
and resources. -/
theorem hasRestrictedNash_of_positive_fullMenus
    (hfull : ∀ (game : Game n m) (background : Fin m → ℝ), (∀ j, 0 < background j) →
      game.HasRestrictedNash background (fun _ => Finset.univ))
    (g : Game n m) (background : Fin m → ℝ) (hbackground : ∀ j, 0 ≤ background j)
    (menu : Fin n → Finset (Fin m)) (hmenu : ∀ i, (menu i).Nonempty) :
    g.HasRestrictedNash background menu := by
  classical
  by_contra hno
  have shifted_pos (ε : ℝ) (hε : 0 < ε) (j : Fin m) :
      0 < background j + ε :=
    add_pos_of_nonneg_of_pos (hbackground j) hε
  have fails (s : Fin n → Fin m) : ∀ᶠ ε : ℝ in 𝓝 0, ∀ hε : 0 < ε,
      ¬ (completeMenus g menu ε hε).RestrictedNash
        (fun j => background j + ε) (fun _ => Finset.univ) s := by
    by_cases hs : ∀ i, s i ∈ menu i
    · -- For a legal profile, its original strict improvement persists.
      have fail_cmp : ¬ ∀ i j, j ∈ menu i → j ≠ s i →
          (g.reward j * g.weight i j) * (background (s i) + g.load s (s i)) ≤
            (g.reward (s i) * g.weight i (s i)) *
              (background j + g.load s j + g.weight i j) := by
        intro hcmp
        exact hno ⟨s, (g.restrictedNash_iff_cross background hbackground menu s).mpr
          ⟨hs, hcmp⟩⟩
      push_neg at fail_cmp
      obtain ⟨i, j, hj, hne, hstrict⟩ := fail_cmp
      let lhs (ε : ℝ) := (g.reward j * g.weight i j) *
        (background (s i) + ε + g.load s (s i))
      let rhs (ε : ℝ) := (g.reward (s i) * g.weight i (s i)) *
        (background j + ε + g.load s j + g.weight i j)
      have hlhs : Continuous lhs := by dsimp [lhs]; fun_prop
      have hrhs : Continuous rhs := by dsimp [rhs]; fun_prop
      have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ), rhs ε < lhs ε :=
        hrhs.continuousAt.eventually_lt hlhs.continuousAt (by simpa [lhs, rhs] using hstrict)
      filter_upwards [hnear] with ε hnear hε hnash
      have hcheck := (((completeMenus g menu ε hε).restrictedNash_iff_cross
        (fun k => background k + ε) (fun k => (shifted_pos ε hε k).le)
        (fun _ => Finset.univ) s).mp hnash).2 i j (Finset.mem_univ j) hne
      rw [completeMenus_load_eq g menu ε hε s hs (s i),
        completeMenus_load_eq g menu ε hε s hs j] at hcheck
      have hle : lhs ε ≤ rhs ε := by
        simpa [lhs, rhs, completeMenus, perturbedWeight, hj, hs i] using hcheck
      exact (not_lt_of_ge hle) hnear
    · -- A forbidden choice has weight ε², against a background at least ε.
      push_neg at hs
      obtain ⟨i, hi⟩ := hs
      obtain ⟨j, hj⟩ := hmenu i
      have hne : j ≠ s i := fun h => hi (h ▸ hj)
      let target (ε : ℝ) := background j + ε +
        (∑ k ∈ Finset.univ.filter (fun k => s k = j), perturbedWeight g menu ε k j) +
        g.weight i j
      have htarget : Continuous target :=
        ((continuous_const.add continuous_id).add
          (continuous_perturbedLoad g menu s j)).add continuous_const
      have hsmall : Continuous (fun ε : ℝ => g.reward (s i) * ε * target ε) :=
        (continuous_const.mul continuous_id).mul htarget
      have hpositive := mul_pos (g.reward_pos j) (g.weight_pos i j)
      have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ),
          g.reward (s i) * ε * target ε < g.reward j * g.weight i j :=
        hsmall.continuousAt.eventually_lt continuous_const.continuousAt (by simpa using hpositive)
      filter_upwards [hnear] with ε hnear hε hnash
      have hcheck := (((completeMenus g menu ε hε).restrictedNash_iff_cross
        (fun k => background k + ε) (fun k => (shifted_pos ε hε k).le)
        (fun _ => Finset.univ) s).mp hnash).2 i j (Finset.mem_univ j) hne
      let current := background (s i) + ε + (completeMenus g menu ε hε).load s (s i)
      change (g.reward j * perturbedWeight g menu ε i j) * current ≤
        (g.reward (s i) * perturbedWeight g menu ε i (s i)) *
          (background j + ε + (completeMenus g menu ε hε).load s j +
            perturbedWeight g menu ε i j) at hcheck
      simp only [perturbedWeight, if_pos hj, if_neg hi] at hcheck
      change (g.reward j * g.weight i j) * current ≤
        (g.reward (s i) * ε ^ 2) * target ε at hcheck
      have hcurrent : ε ≤ current := by
        dsimp only [current]
        linarith [(completeMenus g menu ε hε).load_nonneg s (s i), hbackground (s i)]
      have hstrict : (g.reward (s i) * ε ^ 2) * target ε <
          (g.reward j * g.weight i j) * current := calc
        _ = (g.reward (s i) * ε * target ε) * ε := by ring
        _ < (g.reward j * g.weight i j) * ε := mul_lt_mul_of_pos_right hnear hε
        _ ≤ _ := mul_le_mul_of_nonneg_left hcurrent hpositive.le
      exact (not_lt_of_ge hcheck) hstrict
  have hall := Filter.eventually_all.mpr fails
  have hright : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hall⟩ := (hright.and (hall.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨s, hs⟩ := hfull (completeMenus g menu ε hε) (fun j => background j + ε)
    (shifted_pos ε hε)
  exact hall s hε hs

end Ponds.Game
