import FivePlayersPartner
import FivePlayersPosition

/-! Comparing the two pinned answers in easy5_1221/details.md. The player
under comparison is excluded on both resources in both profiles. -/

namespace Ponds.FivePlayers

open Finset

def opponents (s : Profile) (i : Fin 5) (j : Fin 3) : Finset (Fin 5) :=
  (univ.filter fun t => s t = j).erase i

noncomputable def rivals (g : Game 5 3) (s : Profile) (i : Fin 5) (j : Fin 3) : ℝ :=
  ∑ t ∈ opponents s i j, g.weight t j

variable {g : Game 5 3} {p q : Profile} {x y : Fin 3} {i : Fin 5}

private theorem rivals_add (g : Game 5 3) (s : Profile) (i : Fin 5) :
    rivals g s i (s i) + g.weight i (s i) = g.load s (s i) := by
  unfold rivals opponents Game.load
  exact sum_erase_add _ _ (by simp)

private theorem rivals_other (g : Game 5 3) (s : Profile) {j : Fin 3} (hne : j ≠ s i) :
    rivals g s i j = g.load s j := by
  unfold rivals opponents Game.load
  rw [erase_eq_of_not_mem (by simp [hne.symm])]

private theorem rivals_mono {j : Fin 3} (incl : ∀ t, t ≠ i → p t = j → q t = j) :
    rivals g p i j ≤ rivals g q i j := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => (g.weight_pos t j).le)
  intro t ht
  simp only [opponents, mem_erase, mem_filter, mem_univ, true_and] at ht ⊢
  exact ⟨ht.1, incl t ht.1 ht.2⟩

private theorem current_le_entry (change : p i ≠ q i)
    (le : rivals g q i (p i) ≤ rivals g p i (p i)) :
    g.payoff p i ≤ g.deviationPayoff q i (p i) := by
  rw [Game.payoff, Game.deviationPayoff, ← rivals_other g q change, ← rivals_add]
  apply div_le_div_of_nonneg_left (mul_pos (g.reward_pos _) (g.weight_pos _ _)).le
    _ (add_le_add_right le _)
  rw [rivals_other g q change]
  exact add_pos_of_nonneg_of_pos (g.load_nonneg _ _) (g.weight_pos _ _)

/-- If a free player changes action and competition on their previous
resource does not grow, competition on the new resource strictly falls. -/
theorem rivals_decrease (gp : g.GeneralPosition 0)
    (hp : PinnedAnswer g x p) (hq : PinnedAnswer g y q)
    (hi : i ≠ 0) (change : p i ≠ q i)
    (old : rivals g q i (p i) ≤ rivals g p i (p i)) :
    rivals g q i (q i) < rivals g p i (q i) := by
  by_contra! h
  have ne : g.payoff p i ≠ g.deviationPayoff p i (q i) := by
    simpa [Game.backgroundPayoff, Game.backgroundDeviationPayoff, Game.payoff,
      Game.deviationPayoff] using gp.payoffs p i (q i) change.symm
  have strict := lt_of_le_of_ne (hp.2 i hi _ change.symm) ne.symm
  exact not_le_of_gt strict ((current_le_entry change old).trans
    ((hq.2 i hi _ change).trans (current_le_entry change.symm h)))

/-- When a partner leaves A without a decrease in the weight of rivals
on the new resource, A must gain enough weight to exceed that of zero. -/
theorem partner_requires_two (h : OrderedFailure g) (gp : g.GeneralPosition 0)
    (hp : PinnedAnswer g 0 p) (shape : PairShape p) (hq : PinnedAnswer g y q)
    (hi : i ≠ 0) (ha : p i = 0) (leave : q i ≠ 0)
    (more : rivals g p i (q i) ≤ rivals g q i (q i)) : 2 ≤ countAt q 0 := by
  by_contra! small
  have le : g.load q 0 ≤ g.weight 0 0 := by
    let S := univ.filter fun t => q t = 0
    change (∑ t ∈ S, g.weight t 0) ≤ _
    change S.card < 2 at small
    rcases Nat.eq_zero_or_pos S.card with hc | hc
    · rw [card_eq_zero.mp hc, sum_empty]
      exact (g.weight_pos 0 0).le
    obtain ⟨t, ht⟩ := card_eq_one.mp (show S.card = 1 by omega)
    rw [ht, sum_singleton]
    exact h.2.2.1.antitone (Fin.zero_le t)
  have old : rivals g q i (p i) ≤ rivals g p i (p i) := by
    have hu := rivals_add g p i
    rw [ha, pair_load hp shape hi ha] at hu
    rw [ha, rivals_other g q leave.symm, add_right_cancel hu]
    exact le
  exact not_le_of_gt (rivals_decrease gp hp hq hi (by rw [ha]; exact leave.symm) old) more

theorem target_load_lt (h : OrderedFailure g) (hp : PinnedAnswer g 0 p)
    (shape : PairShape p) (move : Improves g p y) : g.load p y < g.weight 0 y := by
  have high := above_half h hp shape
  have hr := h.2.1.antitone (Fin.zero_le y)
  have hh : g.reward y / 2 < g.deviationPayoff p 0 y :=
    lt_trans (div_le_div_of_nonneg_right hr (by norm_num) |>.trans_lt high) move
  rw [Game.deviationPayoff, lt_div_iff₀
    (add_pos_of_nonneg_of_pos (g.load_nonneg p y) (g.weight_pos 0 y))] at hh
  apply lt_of_mul_lt_mul_left _ (g.reward_pos y).le
  linarith only [hh]

private theorem joined_target (h : OrderedFailure g)
    (hp : PinnedAnswer g 0 p) (shape : PairShape p)
    (move : Improves g p y) (hq : PinnedAnswer g y q)
    (hi : i ≠ 0) (left : p i ≠ y) (joined : q i = y) :
    rivals g p i (q i) < rivals g q i (q i) := by
  rw [joined, rivals_other g p left.symm]
  have hz : g.weight 0 y ≤ rivals g q i y :=
    single_le_sum (fun t _ => (g.weight_pos t y).le) (by simp [opponents, hi.symm, hq.1])
  exact (target_load_lt h hp shape move).trans_le hz

theorem following_partner (h : OrderedFailure g) (gp : g.GeneralPosition 0)
    (hp : PinnedAnswer g 0 p) (shape : PairShape p)
    (move : Improves g p y) (hq : PinnedAnswer g y q) (hy : y ≠ 0)
    (hi : i ≠ 0) (ha : p i = 0) (joined : q i = y) : 2 ≤ countAt q 0 :=
  partner_requires_two h gp hp shape hq hi ha (by rwa [joined])
    (joined_target h hp shape move hq hi (by rw [ha]; exact hy.symm) joined).le

/-- Every new co-resident of zero at the profitable target must have
a new rival on the resource they left. This covers AABCC / BAABC and
AABCC / BABBC, independently of the order of the four free players. -/
theorem new_rival_required (h : OrderedFailure g) (gp : g.GeneralPosition 0)
    (hp : PinnedAnswer g 0 p) (shape : PairShape p)
    (move : Improves g p y) (hq : PinnedAnswer g y q)
    (hi : i ≠ 0) (left : p i ≠ y) (joined : q i = y) :
    ∃ t, q t = p i ∧ p t ≠ p i := by
  by_contra! none
  have old : rivals g q i (p i) ≤ rivals g p i (p i) := rivals_mono (fun t _ => none t)
  have less := rivals_decrease gp hp hq hi (by rwa [joined]) old
  exact not_le_of_gt less (joined_target h hp shape move hq hi left joined).le

/-- Labels refer to the rows of the two answers, not to the weight order.
The relabelling of free players is arbitrary and common to both answers. -/
theorem exclude_BCABC (h : OrderedFailure g) (gp : g.GeneralPosition 0)
    (hp : PinnedAnswer g 0 p) (shape : PairShape p) (hq : PinnedAnswer g x q)
    (e : Equiv.Perm (Fin 5)) (hz : e 0 = 0)
    (P : p ∘ e = ![0, 0, x, x, y]) (Q : q ∘ e = ![x, y, 0, x, y])
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) : False := by
  have hi : e 1 ≠ 0 := hz ▸ e.injective.ne (by decide : (1 : Fin 5) ≠ 0)
  have ha : p (e 1) = 0 := congrFun P 1
  have hc : q (e 1) = y := congrFun Q 1
  have more : rivals g p (e 1) (q (e 1)) ≤ rivals g q (e 1) (q (e 1)) := by
    rw [hc]
    apply rivals_mono
    intro t _
    obtain ⟨k, rfl⟩ := e.surjective t
    change (p ∘ e) k = y → (q ∘ e) k = y
    rw [P, Q]
    fin_cases k <;> simp [hy.symm, hxy]
  have ht := partner_requires_two h gp hp shape hq hi ha (by rwa [hc]) more
  have hu : univ.filter (fun t => q t = 0) = {e 2} := by
    ext t
    obtain ⟨k, rfl⟩ := e.surjective t
    simp only [mem_filter, mem_univ, true_and, mem_singleton, e.injective.eq_iff]
    change (q ∘ e) k = 0 ↔ k = 2
    rw [Q]
    fin_cases k <;> simp [hx, hy]
  simp [countAt, hu] at ht

theorem exclude_BAABC_BABBC (h : OrderedFailure g) (gp : g.GeneralPosition 0)
    (hp : PinnedAnswer g 0 p) (shape : PairShape p)
    (move : Improves g p x) (hq : PinnedAnswer g x q)
    (e : Equiv.Perm (Fin 5)) (hz : e 0 = 0)
    (P : p ∘ e = ![0, 0, x, y, y])
    (Q : q ∘ e = ![x, 0, 0, x, y] ∨ q ∘ e = ![x, 0, x, x, y])
    (hy : y ≠ 0) (hxy : x ≠ y) : False := by
  have hi : e 3 ≠ 0 := hz ▸ e.injective.ne (by decide : (3 : Fin 5) ≠ 0)
  have hc : p (e 3) = y := congrFun P 3
  have hb : q (e 3) = x := by rcases Q with hq | hq <;> exact congrFun hq 3
  obtain ⟨t, hq', hp'⟩ := new_rival_required h gp hp shape move hq hi
    (by rw [hc]; exact hxy.symm) hb
  rw [hc] at hq' hp'
  obtain ⟨k, rfl⟩ := e.surjective t
  change (q ∘ e) k = y at hq'
  change (p ∘ e) k ≠ y at hp'
  rw [P] at hp'
  rcases Q with hq | hq <;> rw [hq] at hq' <;>
    fin_cases k <;> simp [hy.symm, hxy] at hq' hp'

end Ponds.FivePlayers
