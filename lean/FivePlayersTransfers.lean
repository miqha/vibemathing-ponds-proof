import FivePlayersRivals

/-! Movement between the two answers. Resource 0 is A, x and y stand for
the two possible orders of B and C. All loads here use the original units. -/

namespace Ponds.FivePlayers

open Finset
open private rivals_add rivals_other rivals_mono from FivePlayersRivals
open private payoff_le_half_for_lighter from FivePlayers

variable {g : Game 5 3} {p q : Profile} {x y : Fin 3} {i : Fin 5}

/-- The payoff offered to zero at j, including when zero is already there. -/
private noncomputable def offer (g : Game 5 3) (p : Profile) (j : Fin 3) : ℝ :=
  g.reward j * g.weight 0 j / (rivals g p 0 j + g.weight 0 j)

private theorem offer_here (g : Game 5 3) (p : Profile) (hx : p 0 = x) :
    offer g p x = g.payoff p 0 := by
  rw [← hx, offer, rivals_add, Game.payoff]

private theorem offer_away (g : Game 5 3) (p : Profile) (hx : x ≠ p 0) :
    offer g p x = g.deviationPayoff p 0 x := by
  rw [offer, rivals_other g p hx, Game.deviationPayoff]

private theorem offer_anti (le : rivals g p 0 x ≤ rivals g q 0 x) :
    offer g q x ≤ offer g p x := by
  have hn : 0 ≤ rivals g p 0 x := sum_nonneg fun t _ => (g.weight_pos t x).le
  exact div_le_div_of_nonneg_left (mul_pos (g.reward_pos x) (g.weight_pos 0 x)).le
    (add_pos_of_nonneg_of_pos hn (g.weight_pos 0 x)) (add_le_add_right le _)

private theorem improves_offer (hp : p 0 = x) (hy : y ≠ x) (move : Improves g p y) :
    offer g p x < offer g p y := by
  rw [offer_here g p hp, offer_away g p (x := y) (by rwa [hp])]
  exact move

private theorem new_at_target (less : offer g q x < offer g p x) :
    ∃ k, k ≠ 0 ∧ p k ≠ x ∧ q k = x := by
  by_contra! none
  apply not_le_of_gt less
  apply offer_anti
  exact rivals_mono fun k hk hq => Classical.byContradiction fun hp => none k hk hp hq

private theorem partner_rivals (g : Game 5 3) (p : Profile) :
    partnerWeight g 0 p = rivals g p 0 0 := by
  have he : opponents p 0 0 = univ.filter (fun t => t ≠ 0 ∧ p t = 0) := by
    ext t
    simp [opponents]
  rw [rivals, he, sum_filter, partnerWeight]

theorem unique_partner (h : OrderedFailure g) (hp : PinnedAnswer g 0 p) (shape : PairShape p)
    (hi : i ≠ 0) (ha : p i = 0) {k : Fin 5} (hk : k ≠ 0) (hs : p k = 0) : k = i := by
  apply h.2.2.2 0
  exact add_left_cancel ((pair_load hp shape hk hs).symm.trans (pair_load hp shape hi ha))

private theorem third_resource {z : Fin 3} (hy : y ≠ 0) (hxy : x ≠ y)
    (hx : x ≠ 0) (h0 : z ≠ 0) (hz : z ≠ x) : z = y := by omega

private theorem from_third (h : OrderedFailure g) (hp : PinnedAnswer g 0 p) (shape : PairShape p)
    (hi : i ≠ 0) (ha : p i = 0) (other : q i ≠ x)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (less : offer g q x < offer g p x) : ∃ k, k ≠ 0 ∧ p k = y ∧ q k = x := by
  obtain ⟨k, hk, hp', hq'⟩ := new_at_target less
  refine ⟨k, hk, third_resource hy hxy hx ?_ hp', hq'⟩
  intro hs
  rw [unique_partner h hp shape hi ha hk hs] at hq'
  exact other hq'

/-- The partner in P is no heavier than the one in Q. B is profitable only in P. -/
theorem opposite_new (hp : Only g x y p) (hq : Only g y x q) (hx : x ≠ 0)
    (le : partnerWeight g 0 p ≤ partnerWeight g 0 q) :
    ∃ k, k ≠ 0 ∧ p k ≠ x ∧ q k = x := by
  rw [partner_rivals, partner_rivals] at le
  apply new_at_target (g := g)
  calc
    offer g q x ≤ offer g q 0 := by
      rw [offer_here g q hq.1.1, offer_away g q (x := x) (by rwa [hq.1.1])]
      exact le_of_not_gt hq.2.2
    _ ≤ offer g p 0 := offer_anti le
    _ < offer g p x := improves_offer hp.1.1 hx hp.2.1

/-- If the partner is retained, Q is also a minimizer. Interchanging P
and Q together with x and y preserves the premise of the opposite case. -/
theorem opposite_swap (h : OrderedFailure g) (hp : Only g x y p) (hq : Only g y x q)
    (sp : PairShape p) (sq : PairShape q) (hi : i ≠ 0) (ha : p i = 0) (stay : q i = 0)
    (minimal : Minimal g (SingleTarget g) p) (single : SingleTarget g q) :
    Minimal g (SingleTarget g) q := by
  refine ⟨single, fun t ht => ?_⟩
  have he : partnerWeight g 0 q = partnerWeight g 0 p := by
    rw [partnerWeight_eq g 0 q i hi stay (fun _ => unique_partner h hq.1 sq hi stay),
        partnerWeight_eq g 0 p i hi ha (fun _ => unique_partner h hp.1 sp hi ha)]
  exact he.trans_le (minimal.2 t ht)

/-- With the same partner in two A-answers, both directions of exchange
occur. A one-way exchange would contradict stability of the first mover. -/
theorem opposite_exchange (h : OrderedFailure g) (gp : g.GeneralPosition 0)
    (hp : Only g x y p) (hq : Only g y x q) (sp : PairShape p) (sq : PairShape q)
    (hi : i ≠ 0) (ha : p i = 0) (stay : q i = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (le : partnerWeight g 0 p ≤ partnerWeight g 0 q) :
    (∃ k, p k = y ∧ q k = x) ∧ (∃ t, p t = x ∧ q t = y) := by
  obtain ⟨k, hk, hn, hb⟩ := opposite_new hp hq hx le
  have hc : p k = y := by
    apply third_resource hy hxy hx _ hn
    intro hs
    rw [unique_partner h hp.1 sp hi ha hk hs, stay] at hb
    exact hx hb.symm
  refine ⟨⟨k, hc, hb⟩, ?_⟩
  by_contra! none
  have old : rivals g q k (p k) ≤ rivals g p k (p k) := by
    rw [hc]
    apply rivals_mono
    intro t _ ht
    have ht0 : t ≠ 0 := by rintro rfl; exact hy (ht.symm.trans hq.1.1)
    apply third_resource hy hxy hx _ (fun hx' => none t hx' ht)
    intro hs
    rw [unique_partner h hp.1 sp hi ha ht0 hs, stay] at ht
    exact hy ht.symm
  have less := rivals_decrease gp hp.1 hq.1 hk (by rw [hc, hb]; exact hxy.symm) old
  apply not_le_of_gt less
  rw [hb]
  apply rivals_mono
  intro t _ ht
  have ht0 : t ≠ 0 := by rintro rfl; exact hx (ht.symm.trans hp.1.1)
  apply third_resource hx hxy.symm hy _ (none t ht)
  intro hs
  rw [unique_partner h hq.1 sq hi stay ht0 hs, ha] at ht
  exact hx ht.symm

private theorem returning_less (hp : PinnedAnswer g 0 p) (shape : PairShape p)
    (hi : i ≠ 0) (ha : p i = 0) (hx : x ≠ 0) (move : Improves g p x)
    (hq : PinnedAnswer g x q) (back : Improves g q 0)
    (big : g.weight i 0 ≤ g.load q 0) : offer g q x < offer g p x := by
  have he := rivals_add g p 0
  rw [hp.1, pair_load hp shape hi ha, add_comm] at he
  have le : rivals g p 0 0 ≤ rivals g q 0 0 := by
    rw [add_left_cancel he, rivals_other g q (i := 0) (j := 0) (by rw [hq.1]; exact hx.symm)]
    exact big
  exact (improves_offer hq.1 hx.symm back).trans
    ((offer_anti le).trans_lt (improves_offer hp.1 hx move))

/-- When the partner stays on A in the return case, the extra mass on
B forces a transfer from C and a reverse transfer from B. -/
theorem return_exchange (h : OrderedFailure g) (gp : g.GeneralPosition 0)
    (hp : PinnedAnswer g 0 p) (shape : PairShape p)
    (hi : i ≠ 0) (ha : p i = 0) (stay : q i = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (move : Improves g p x)
    (hq : PinnedAnswer g x q) (back : Improves g q 0) :
    (∃ k, p k = y ∧ q k = x) ∧ (∃ t, p t = x ∧ q t = y) := by
  have big := g.weight_le_load_of_choice q i
  rw [stay] at big
  have less := returning_less hp shape hi ha hx move hq back big
  obtain ⟨k, hk, hc, hb⟩ := from_third h hp shape hi ha
    (by rw [stay]; exact hx.symm) hx hy hxy less
  obtain ⟨t, ht, hn⟩ := new_rival_required h gp hp shape move hq hk
    (by rw [hc]; exact hxy.symm) hb
  rw [hc] at ht hn
  have ht0 : t ≠ 0 := by rintro rfl; exact hxy (hq.1.symm.trans ht)
  refine ⟨⟨k, hc, hb⟩, t, third_resource hx hxy.symm hy ?_ hn, ht⟩
  intro hs
  rw [unique_partner h hp shape hi ha ht0 hs, stay] at ht
  exact hy ht.symm

/-- If the original partner does not follow zero to B and nobody leaves
C, the offered payoff at B cannot fall and the offer at C cannot rise. -/
theorem change_departure (h : OrderedFailure g) (best : BestPinnedAnswer g 0 x y p)
    (shape : PairShape p) (hi : i ≠ 0) (ha : p i = 0) (other : q i ≠ x)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hq : PinnedAnswer g x q) (change : Improves g q y) : ∃ k, p k = y ∧ q k ≠ y := by
  by_contra! none
  have less : offer g q x < offer g p x := by
    calc
      offer g q x < offer g q y := improves_offer hq.1 hxy.symm change
      _ ≤ offer g p y := offer_anti (rivals_mono fun k _ => none k)
      _ ≤ offer g p x := by
        rw [offer_away g p (x := y) (by rwa [best.1.1]), offer_away g p (x := x) (by rwa [best.1.1])]
        exact best.2.2
  obtain ⟨k, _, hc, hb⟩ := from_third h best.1 shape hi ha other hx hy hxy less
  exact hxy (hb.symm.trans (none k hc))

/-- The HI branch. In an answer with zero alone on B, the A-load is
smaller than the former partner's A-weight. That partner is on C and
every other free player has smaller A-weight. -/
theorem return_alone (h : OrderedFailure g) (hp : PinnedAnswer g 0 p) (shape : PairShape p)
    (hi : i ≠ 0) (ha : p i = 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (move : Improves g p x) (hq : PinnedAnswer g x q) (back : Improves g q 0)
    (alone : ∀ t, t ≠ 0 → q t ≠ x) :
    g.load q 0 < g.weight i 0 ∧ q i = y ∧ g.reward 0 / 2 < g.payoff q i ∧
    ∀ t, t ≠ 0 → t ≠ i → g.weight t 0 < g.weight i 0 := by
  have small : g.load q 0 < g.weight i 0 := by
    by_contra! big
    obtain ⟨k, hk, _, hb⟩ := new_at_target (returning_less hp shape hi ha hx move hq back big)
    exact alone k hk hb
  have heavy (t : Fin 5) (ht : t ≠ 0) (hw : g.weight i 0 ≤ g.weight t 0) :
      q t = y ∧ g.reward 0 / 2 < g.payoff q t := by
    have larger := small.trans_le hw
    have hn : q t ≠ 0 := by
      intro ht'
      have le := g.weight_le_load_of_choice q t
      rw [ht'] at le
      exact not_le_of_gt larger le
    refine ⟨third_resource hy hxy hx hn (alone t ht), ?_⟩
    apply lt_of_lt_of_le _ (hq.2 t ht 0 hn.symm)
    rw [Game.deviationPayoff, lt_div_iff₀ (g.destination_pos q t 0)]
    linarith only [mul_lt_mul_of_pos_left larger (g.reward_pos 0)]
  obtain ⟨hc, high⟩ := heavy i hi le_rfl
  refine ⟨small, hc, high, ?_⟩
  intro t ht hti
  by_contra! big
  obtain ⟨hc', high'⟩ := heavy t ht big
  have le (k : Fin 5) : g.reward (q k) / 2 ≤ g.reward 0 / 2 :=
    div_le_div_of_nonneg_right (h.2.1.antitone (Fin.zero_le _)) (by norm_num)
  rcases le_total (g.weight i y) (g.weight t y) with l | l
  · exact not_le_of_gt high ((payoff_le_half_for_lighter g q i t hti.symm
      (hc.trans hc'.symm) (by rwa [hc])).trans (le i))
  · exact not_le_of_gt high' ((payoff_le_half_for_lighter g q t i hti
      (hc'.trans hc.symm) (by rwa [hc'])).trans (le t))

end Ponds.FivePlayers
