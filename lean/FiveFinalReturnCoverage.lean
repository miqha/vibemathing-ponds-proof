import FiveFinalSelection

/-! Common incentives A to B and B to A. If there is a second answer
with another player on B we use it. Otherwise every B-answer is covered
by the same solo case, with A-weights ordered only within equal groups. -/

namespace Ponds.FivePlayers.Final

open Finset Menus
open Menus.Rename (game profile)

variable {g : Game 5 3} {p q : Profile} {r : Resources}

private theorem solo_covered (checked : ∀ c ∈ returnCases, Excluded c)
    (h : FinalObstruction g) (pairs : AllPairs g) (wide : Wide g) (hr : r 0 = 0)
    (hc : ∀ s, PinnedAnswer g 0 s → Improves g s (r 1))
    (hb : ∀ s, PinnedAnswer g (r 1) s → Improves g s 0)
    (minimum : Minimal g (PinnedAnswer g 0) p)
    (alone : ∀ s, PinnedAnswer g (r 1) s → ∀ i, i ≠ 0 → s i ≠ r 1) : False := by
  obtain ⟨e, a⟩ := select_pair h pairs minimum.1 p hr
  let P := profile e r p
  let c : Config := ⟨.solo,P,P⟩
  have move := hc p minimum.1
  apply checked c a.first.solo (game e r g)
  refine ⟨a.frame, a.sorted, a.main, a.first.partner, a.win move, large_rename e r wide, by simp [c],
    by simp [c, Config.returns], by simp [c], by simp [c, Config.dual], by simp [c, Config.dual],
    a.minimum minimum c.dual (fun _ hs => .inl hs), by simp [c],
    fun _ => a.common hc, fun _ => a.back hb, ?_⟩
  intro _ t
  obtain ⟨s, rfl⟩ := Rename.profile_surjective e r t
  intro hs
  have old := a.answerB.mp hs
  obtain ⟨lt, atC, _, light⟩ := return_alone h.ordered minimum.1 a.shape a.hi a.ha
    a.hx a.hy (targets_ne r) move old (hb s old) (alone s old)
  refine ⟨?_, profile_eq.mpr atC, ?_, ?_⟩
  · intro i hi eq
    exact alone s old (e i) (a.he ▸ e.injective.ne hi) (profile_eq.mp eq)
  · rw [Rename.load]
    simpa only [game, hr] using lt
  · intro k hk hk1
    have le := light (e k) (a.he ▸ e.injective.ne hk) (e.injective.ne hk1)
    simpa only [game, hr] using le

private theorem duel_covered (checked : ∀ c ∈ returnCases, Excluded c)
    (h : FinalObstruction g) (pairs : AllPairs g) (wide : Wide g) (hr : r 0 = 0)
    (hc : ∀ s, PinnedAnswer g 0 s → Improves g s (r 1))
    (hb : ∀ s, PinnedAnswer g (r 1) s → Improves g s 0)
    (minimum : Minimal g (PinnedAnswer g 0) p)
    (hq : PinnedAnswer g (r 1) q) (others : ∃ k, k ≠ 0 ∧ q k = r 1) : False := by
  obtain ⟨e, a⟩ := select_pair h pairs minimum.1 q hr
  let P := profile e r p
  let Q := profile e r q
  let c : Config := ⟨.duel,P,Q⟩
  have move := hc p minimum.1
  have second := a.answerB.mpr hq
  have hz : Q 0 = 1 := second.1
  have scene : Scene c (game e r g) := by
    refine ⟨a.frame, a.sorted, a.main, a.first.partner, a.win move, large_rename e r wide, by simp [c],
      by simp [c, Config.returns], by simp [c], ?_, by simp [c, Config.dual],
      a.minimum minimum c.dual (fun _ hs => .inl hs), by simp [c],
      fun _ => a.common hc, fun _ => a.back hb, by simp [c]⟩
    intro _
    change PinnedAnswer _ (Q 0) Q
    rw [hz]
    exact second
  have test : DuelPair P Q := by
    refine ⟨scene.occupied (by simp [c]) second, ?_, ?_, ?_, ?_⟩
    · obtain ⟨k, hk, atB⟩ := others
      obtain ⟨l, rfl⟩ := e.surjective k
      exact ⟨l, fun hl => hk (hl ▸ a.he), profile_eq.mpr atB⟩
    · intro joined
      exact no_common_partner h.ordered minimum.1 a.shape a.hi a.ha a.hx move hq (hb q hq)
        (profile_eq.mp joined)
    · intro stay
      have ha := (profile_eq.mp stay).trans hr
      have cross := return_exchange h.ordered h.general minimum.1 a.shape a.hi a.ha ha
        a.hx a.hy (targets_ne r) move hq (hb q hq)
      exact ⟨cross_rename e r cross.1, cross_rename e r cross.2⟩
    · intro pe qe
      refine exclude_BCABC (y := r 2) h.ordered h.general minimum.1 a.shape hq e a.he
        ?_ ?_ a.hx a.hy (targets_ne r)
      · simpa only [hr] using profile_letters (a := 0) (b := 0) (c := 1) (d := 1) (f := 2)
          (s := p) (e := e) (r := r) pe
      · simpa only [hr] using profile_letters (s := q) (e := e) (r := r) qe
  exact checked c (duel_mem a.first hz a.sorted.ties test) _ scene

theorem return_covered (checked : ∀ c ∈ returnCases, Excluded c)
    (h : FinalObstruction g) (pairs : AllPairs g) (wide : Wide g) (hr : r 0 = 0)
    (ret : ReturnToFirst g (r 1)) : False := by
  obtain ⟨hc, hb, p, minimum⟩ := ret
  by_cases other : ∃ q, PinnedAnswer g (r 1) q ∧ ∃ k, k ≠ 0 ∧ q k = r 1
  · obtain ⟨q, hq, others⟩ := other
    exact duel_covered checked h pairs wide hr hc hb minimum hq others
  · push_neg at other
    exact solo_covered checked h pairs wide hr hc hb minimum other

end Ponds.FivePlayers.Final
