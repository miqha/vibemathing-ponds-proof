import FiveFinalSelection

/-! Two opposite single-target answers. Reversing their roles requires
a common partner on A, so the minimum is still attained after reversal. -/

namespace Ponds.FivePlayers.Final

open Finset Menus
open Menus.Rename (game profile)

variable {g : Game 5 3} {p q : Profile} {r : Resources}

private theorem reverse_single (hr : r 0 = 0) (hq : Only g (r 2) (r 1) q) :
    SingleTarget g q := by
  rcases order_targets hr with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inr (by rwa [hx, hy] at hq)
  · exact Or.inl (by rwa [hx, hy] at hq)

private theorem single_or_both (h : FinalObstruction g) (hr : r 0 = 0)
    (s : Profile) (hs : PinnedAnswer g 0 s) :
    SingleTarget g s ∨ (Improves g s (r 1) ∧ Improves g s (r 2)) := by
  by_cases hb : Improves g s 1
  · by_cases hc : Improves g s 2
    · right
      rcases order_targets hr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
      · exact ⟨hb, hc⟩
      · exact ⟨hc, hb⟩
    · exact Or.inl (.inl ⟨hs, hb, hc⟩)
  · by_cases hc : Improves g s 2
    · exact Or.inl (.inr ⟨hs, hc, hb⟩)
    exfalso
    apply h.ordered.1
    refine ⟨s, ?_⟩
    intro i j hj
    by_cases hi : i = 0
    · subst i
      rw [hs.1] at hj
      fin_cases j
      · exact (hj rfl).elim
      · exact le_of_not_gt hb
      · exact le_of_not_gt hc
    · exact hs.2 i hi j hj

private theorem oriented (checked : ∀ c ∈ oppositeCases, Excluded c)
    (h : FinalObstruction g) (pairs : AllPairs g) (wide : Wide g) (hr : r 0 = 0)
    (minimum : Minimal g (SingleTarget g) p) (hp : Only g (r 1) (r 2) p)
    (hq : Only g (r 2) (r 1) q)
    (same : ∀ i, i ≠ 0 → p i = 0 → q i = 0 → countAt p (r 1) ≤ countAt q (r 2)) : False := by
  obtain ⟨e, a⟩ := select_pair h pairs hp.1 q hr
  let P := profile e r p
  let Q := profile e r q
  let c : Config := ⟨.opposite,P,Q⟩
  have sq := pairs q hq.1
  have le := minimum.2 q (reverse_single hr hq)
  have second := a.answerA.mpr hq.1
  have test : OppositePair P Q := by
    refine ⟨pair_rename e hr sq, ?_, ?_⟩
    · obtain ⟨k, _, old, new⟩ := opposite_new hp hq a.hx le
      obtain ⟨l, rfl⟩ := e.surjective k
      exact ⟨l, fun hl => old (profile_eq.mp hl), profile_eq.mpr new⟩
    · intro stay
      have ha := (profile_eq.mp stay).trans hr
      have moves := opposite_exchange h.ordered h.general hp hq a.shape sq a.hi a.ha ha
        a.hx a.hy (targets_ne r) le
      refine ⟨cross_rename e r moves.2, ?_⟩
      rw [show P = profile e r p from rfl, show Q = profile e r q from rfl, count_rename, count_rename]
      exact same _ a.hi a.ha ha
  have mem := opposite_mem a.first second.1 a.sorted.ties test
  apply checked c mem (game e r g)
  refine ⟨a.frame, a.sorted, a.main, a.first.partner, a.win hp.2.1, large_rename e r wide, by simp [c],
    fun _ => (best_rename a.he hr (best_of_only hp)).2.2,
    fun _ hm => hp.2.2 ((improves_rename a.he r 2).mp hm), ?_, ?_,
    a.minimum minimum c.dual ?_, by simp [c], by simp [c, Config.returns],
    by simp [c, Config.returns], by simp [c]⟩
  · intro _
    change PinnedAnswer _ (Q 0) Q
    rw [show Q 0 = 0 from second.1]
    exact second
  · intro _
    refine ⟨(improves_rename a.he r 2).mpr hq.2.1, ?_⟩
    rw [if_pos (show c.q 0 = 0 from second.1)]
    exact fun hm => hq.2.2 ((improves_rename a.he r 1).mp hm)
  · intro s hs
    exact (single_or_both h hr s hs).imp_right fun hb => ⟨Or.inl rfl, hb⟩

theorem opposite_covered (checked : ∀ c ∈ oppositeCases, Excluded c)
    (h : FinalObstruction g) (pairs : AllPairs g) (wide : Wide g) (hr : r 0 = 0)
    (opposite : Opposite g (r 1) (r 2)) : False := by
  obtain ⟨p, q, minimum, hp, hq⟩ := opposite
  by_cases same : ∀ i, i ≠ 0 → p i = 0 → q i = 0 → countAt p (r 1) ≤ countAt q (r 2)
  · exact oriented checked h pairs wide hr minimum hp hq same
  push_neg at same
  obtain ⟨i, hi, ha, stay, lt⟩ := same
  have hmin := opposite_swap h.ordered hp hq (pairs _ hp.1) (pairs _ hq.1) hi ha stay
    minimum (reverse_single hr hq)
  let r' := (Equiv.swap (1 : Resource) 2).trans r
  have e0 : r' 0 = 0 := by simp [r', Equiv.swap_apply_def, hr]
  have e1 : r' 1 = r 2 := by simp [r']
  have e2 : r' 2 = r 1 := by simp [r']
  apply oriented (p := q) (q := p) checked h pairs wide e0 hmin
  · rwa [e1, e2]
  · rwa [e1, e2]
  · intro _ _ _ _
    rw [e1, e2]
    exact lt.le

end Ponds.FivePlayers.Final
