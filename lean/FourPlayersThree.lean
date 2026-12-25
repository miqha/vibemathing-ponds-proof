import Model
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Semantic reduction for the four-player, three-resource certificate

This module follows `experiments/easy4_1221/README.md`, §§ 1–3. The finite
certificate claim below is a proposition and is an explicit hypothesis of the
reduction theorem. The replay of the certificate is a separate obligation.
-/

open scoped BigOperators

namespace Ponds.FourPlayersThree

abbrev Player := Fin 4
abbrev Resource := Fin 3
abbrev Profile := Player → Resource

def subsetLoad (g : Game 4 3) (j : Resource) (players : Finset Player) : ℝ :=
  ∑ i ∈ players, g.weight i j

private theorem subsetLoad_nonneg (g : Game 4 3) (j : Resource) (S : Finset Player) :
    0 ≤ subsetLoad g j S :=
  Finset.sum_nonneg fun i _ => (g.weight_pos i j).le

private theorem subsetLoad_pos (g : Game 4 3) (j : Resource) (S : Finset Player)
    (hS : S.Nonempty) : 0 < subsetLoad g j S :=
  Finset.sum_pos (fun i _ => g.weight_pos i j) hS

private theorem subsetLoad_insert (g : Game 4 3) (j : Resource) (S : Finset Player)
    (i : Player) (hi : i ∉ S) :
    subsetLoad g j (insert i S) = subsetLoad g j S + g.weight i j := by
  simp [subsetLoad, Finset.sum_insert hi, add_comm]

noncomputable def logReward (g : Game 4 3) (j : Resource) : ℝ :=
  Real.log (g.reward j) - Real.log (g.reward 2)

noncomputable def logLoad (g : Game 4 3) (j : Resource) (players : Finset Player) : ℝ :=
  Real.log (subsetLoad g j players) - Real.log (g.weight 0 j)

def occupants (s : Profile) (j : Resource) : Finset Player :=
  Finset.univ.filter fun i => s i = j

def score (p : Resource → ℝ) (Y : Resource → Finset Player → ℝ)
    (s : Profile) (i : Player) (j : Resource) : ℝ :=
  p j + Y j {i} - Y j (insert i (occupants s j))

private theorem log_contract (t a b : ℝ) (ht : 0 ≤ t)
    (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) :
    0 ≤ Real.log (t + a) - Real.log (t + b) ∧
      Real.log (t + a) - Real.log (t + b) ≤ Real.log a - Real.log b := by
  have hta : 0 < t + a := add_pos_of_nonneg_of_pos ht ha
  have htb : 0 < t + b := add_pos_of_nonneg_of_pos ht hb
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log htb (add_le_add_left hab t))
  · have hratio : (t + a) / (t + b) ≤ a / b := by
      apply (div_le_div_iff₀ htb hb).2
      nlinarith only [mul_nonneg ht (sub_nonneg.mpr hab)]
    rw [← Real.log_div hta.ne' htb.ne', ← Real.log_div ha.ne' hb.ne']
    exact Real.log_le_log (div_pos hta htb) hratio

theorem logLoad_grows (g : Game 4 3) (j : Resource)
    (S : Finset Player) (i : Player) (hS : S.Nonempty) (hi : i ∉ S) :
    logLoad g j S < logLoad g j (insert i S) := by
  have hlt : subsetLoad g j S < subsetLoad g j (insert i S) := by
    rw [subsetLoad_insert g j S i hi]
    linarith only [g.weight_pos i j]
  exact sub_lt_sub_right (Real.log_lt_log (subsetLoad_pos g j S hS) hlt) _

theorem logLoad_contracts (g : Game 4 3) (j : Resource)
    (S : Finset Player) (i k : Player) (hi : i ∉ S) (hk : k ∉ S) :
    let x := logLoad g j {i} - logLoad g j {k}
    let z := logLoad g j (insert i S) - logLoad g j (insert k S)
    (0 ≤ z ∧ z ≤ x) ∨ (x ≤ z ∧ z ≤ 0) := by
  dsimp [logLoad]
  rw [subsetLoad_insert g j S i hi, subsetLoad_insert g j S k hk]
  have hsi : subsetLoad g j {i} = g.weight i j := by simp [subsetLoad]
  have hsk : subsetLoad g j {k} = g.weight k j := by simp [subsetLoad]
  simp only [hsi, hsk]
  by_cases h : g.weight k j ≤ g.weight i j
  · obtain ⟨hz, hzx⟩ :=
      log_contract _ _ _ (subsetLoad_nonneg g j S) (g.weight_pos i j) (g.weight_pos k j) h
    exact Or.inl ⟨by linarith only [hz], by linarith only [hzx]⟩
  · obtain ⟨hz, hzx⟩ :=
      log_contract _ _ _ (subsetLoad_nonneg g j S) (g.weight_pos k j) (g.weight_pos i j)
        (le_of_lt (lt_of_not_ge h))
    exact Or.inr ⟨by linarith only [hzx], by linarith only [hz]⟩

private theorem score_eq_log_offer (g : Game 4 3) (s : Profile) (i : Player)
    (j : Resource) :
    score (logReward g) (logLoad g) s i j =
      Real.log (g.reward j * g.weight i j / subsetLoad g j (insert i (occupants s j))) -
        Real.log (g.reward 2) := by
  have hden := subsetLoad_pos g j (insert i (occupants s j)) ⟨i, Finset.mem_insert_self _ _⟩
  rw [Real.log_div (mul_pos (g.reward_pos j) (g.weight_pos i j)).ne' hden.ne',
      Real.log_mul (g.reward_pos j).ne' (g.weight_pos i j).ne']
  have hsingleton : subsetLoad g j {i} = g.weight i j := by simp [subsetLoad]
  simp only [score, logReward, logLoad, hsingleton]
  ring

private theorem admittedLoad_eq (g : Game 4 3) (s : Profile) (i : Player)
    (j : Resource) (hne : j ≠ s i) :
    subsetLoad g j (insert i (occupants s j)) = g.load s j + g.weight i j := by
  have hnot : i ∉ occupants s j := by simp [occupants, Ne.symm hne]
  rw [subsetLoad_insert g j (occupants s j) i hnot]
  rfl

private theorem currentLoad_eq (g : Game 4 3) (s : Profile) (i : Player) :
    subsetLoad g (s i) (insert i (occupants s (s i))) = g.load s (s i) := by
  have hmem : i ∈ occupants s (s i) := by simp [occupants]
  rw [Finset.insert_eq_of_mem hmem]
  rfl

theorem score_improves_iff (g : Game 4 3) (s : Profile) (i : Player)
    (j : Resource) (hne : j ≠ s i) :
    score (logReward g) (logLoad g) s i (s i) <
        score (logReward g) (logLoad g) s i j ↔
      g.payoff s i < g.deviationPayoff s i j := by
  have hdeviation_pos : 0 < g.deviationPayoff s i j := by
    rw [Game.deviationPayoff, ← admittedLoad_eq g s i j hne]
    exact div_pos (mul_pos (g.reward_pos j) (g.weight_pos i j))
      (subsetLoad_pos g j _ ⟨i, Finset.mem_insert_self _ _⟩)
  have hcurrent_pos : 0 < g.payoff s i := by
    rw [Game.payoff, ← currentLoad_eq g s i]
    exact div_pos (mul_pos (g.reward_pos (s i)) (g.weight_pos i (s i)))
      (subsetLoad_pos g (s i) _ ⟨i, Finset.mem_insert_self _ _⟩)
  rw [score_eq_log_offer, score_eq_log_offer, admittedLoad_eq g s i j hne,
      currentLoad_eq g s i]
  change Real.log (g.payoff s i) - Real.log (g.reward 2) <
      Real.log (g.deviationPayoff s i j) - Real.log (g.reward 2) ↔ _
  rw [sub_lt_sub_iff_right, Real.log_lt_log_iff hcurrent_pos hdeviation_pos]

/-- The 227 initial conditions of the existing finite argument and its
normalization identities. Growth and contraction use nonempty base sets. -/
structure Relaxation (p : Resource → ℝ) (Y : Resource → Finset Player → ℝ) : Prop where
  reward_zero : p 2 = 0
  reward_order : p 2 ≤ p 1 ∧ p 1 ≤ p 0
  load_zero : ∀ j, Y j {0} = 0
  weight_order : ∀ i k, i < k → Y 0 {k} ≤ Y 0 {i}
  growth : ∀ j S i, S.Nonempty → i ∉ S → Y j S < Y j (insert i S)
  contraction : ∀ j S i k, S.Nonempty → i < k → i ∉ S → k ∉ S →
    let x := Y j {i} - Y j {k}
    let z := Y j (insert i S) - Y j (insert k S)
    (0 ≤ z ∧ z ≤ x) ∨ (x ≤ z ∧ z ≤ 0)
  no_nash : ∀ s, ∃ i j, j ≠ s i ∧ score p Y s i (s i) < score p Y s i j

/-- The remaining finite unsatisfiability, to be proved by replaying the
arithmetic and Boolean certificate in `experiments/easy4_1221/proof.json.gz`. -/
def CertificateClaim : Prop :=
  ∀ p Y, Relaxation p Y → False

theorem hasNash_of_certificate (checked : CertificateClaim) (g : Game 4 3)
    (hr : g.reward 2 ≤ g.reward 1 ∧ g.reward 1 ≤ g.reward 0)
    (hw : ∀ i k : Player, i < k → g.weight k 0 ≤ g.weight i 0) :
    g.HasNash := by
  classical
  by_contra hnone
  apply checked (logReward g) (logLoad g)
  constructor
  · simp [logReward]
  · exact ⟨sub_le_sub_right (Real.log_le_log (g.reward_pos 2) hr.1) _,
      sub_le_sub_right (Real.log_le_log (g.reward_pos 1) hr.2) _⟩
  · intro j
    simp [logLoad, subsetLoad]
  · intro i k hik
    have hlog := Real.log_le_log (g.weight_pos k 0) (hw i k hik)
    simpa [logLoad, subsetLoad] using sub_le_sub_right hlog (Real.log (g.weight 0 0))
  · exact logLoad_grows g
  · intro j S i k _ _ hi hk
    exact logLoad_contracts g j S i k hi hk
  · intro s
    obtain ⟨i, j, hne, hbetter⟩ := g.noNash_iff_strict_deviations.1 hnone s
    exact ⟨i, j, hne, (score_improves_iff g s i j hne).2 hbetter⟩

private def relabel (g : Game 4 3) (players : Equiv.Perm Player)
    (resources : Equiv.Perm Resource) : Game 4 3 where
  reward j := g.reward (resources j)
  weight i j := g.weight (players i) (resources j)
  reward_pos j := g.reward_pos (resources j)
  weight_pos i j := g.weight_pos (players i) (resources j)

private def originalProfile (players : Equiv.Perm Player) (resources : Equiv.Perm Resource)
    (s : Profile) : Profile :=
  fun i => resources (s (players.symm i))

private theorem relabel_load (g : Game 4 3) (players : Equiv.Perm Player)
    (resources : Equiv.Perm Resource) (s : Profile) (j : Resource) :
    (relabel g players resources).load s j =
      g.load (originalProfile players resources s) (resources j) := by
  simp only [Game.load, Finset.sum_filter, relabel]
  refine Fintype.sum_equiv players _ _ ?_
  intro i
  simp [originalProfile]

private theorem hasNash_of_relabel (g : Game 4 3) (players : Equiv.Perm Player)
    (resources : Equiv.Perm Resource) (h : (relabel g players resources).HasNash) :
    g.HasNash := by
  obtain ⟨s, hs⟩ := h
  refine ⟨originalProfile players resources s, ?_⟩
  intro i j hij
  let i' := players.symm i
  let j' := resources.symm j
  have hij' : j' ≠ s i' := by
    intro he
    apply hij
    simpa [i', j', originalProfile] using congrArg resources he
  have hnew := hs i' j' hij'
  rw [Game.deviationPayoff, Game.payoff, relabel_load, relabel_load] at hnew
  simpa [Game.deviationPayoff, Game.payoff, relabel, originalProfile, i', j'] using hnew

/-- The finite certificate claim suffices for the convention in `PROBLEM.md`
with arbitrary positive rewards and weights, including ties. -/
theorem fourPlayersThreeResources_of_certificate (checked : CertificateClaim) :
    FourPlayersThreeResources := by
  intro g
  let resources := Tuple.sort (fun j : Resource => -g.reward j)
  let players := Tuple.sort (fun i : Player => -g.weight i (resources 0))
  let sorted := relabel g players resources
  have hr : Antitone sorted.reward := by
    intro j k hjk
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun l : Resource => -g.reward l) hjk)
  have hw : ∀ i k : Player, i < k → sorted.weight k 0 ≤ sorted.weight i 0 := by
    intro i k hik
    exact neg_le_neg_iff.mp
      (Tuple.monotone_sort (fun l : Player => -g.weight l (resources 0)) hik.le)
  have hs := hasNash_of_certificate checked sorted ⟨hr (by decide), hr (by decide)⟩ hw
  exact hasNash_of_relabel g players resources hs

end Ponds.FourPlayersThree
