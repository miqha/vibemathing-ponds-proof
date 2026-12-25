import FiveFinalSelection

/-! A common move from A to B, followed by a response where C is
profitable and returning to A is weakly worse than staying. -/

namespace Ponds.FivePlayers.Final

open Finset Menus
open Menus.Rename (game profile)

variable {g : Game 5 3} {r : Resources}

theorem change_covered (checked : ∀ c ∈ changeCases, Excluded c)
    (h : FinalObstruction g) (pairs : AllPairs g) (wide : Wide g) (hr : r 0 = 0)
    (change : ChangeTarget g (r 1) (r 2)) : False := by
  obtain ⟨hc, ⟨p, minimum⟩, q, hq, restricted, gain⟩ := change
  have best := minimum.1
  obtain ⟨e, a⟩ := select_pair h pairs best.1 q hr
  let P := profile e r p
  let Q := profile e r q
  let c : Config := ⟨.change,P,Q⟩
  have second := a.answerB.mpr hq
  have hz : Q 0 = 1 := second.1
  have no : ¬ Improves g q 0 :=
    not_lt_of_ge (restricted.2.2 0 (Or.inl rfl) (by rw [hq.1]; exact a.hx.symm))
  have scene : Scene c (game e r g) := by
    refine ⟨a.frame, a.sorted, a.main, a.first.partner, a.win best.2.1, large_rename e r wide, by simp [c],
      fun _ => (best_rename a.he hr best).2.2, by simp [c], ?_, ?_,
      a.minimum minimum c.dual ?_, by simp [c], fun _ => a.common hc,
      by simp [c, Config.returns], by simp [c]⟩
    · intro _
      change PinnedAnswer _ (Q 0) Q
      rw [hz]
      exact second
    · intro _
      refine ⟨(improves_rename a.he r 2).mpr gain, ?_⟩
      rw [if_neg (show c.q 0 ≠ 0 by change Q 0 ≠ 0; rw [hz]; decide)]
      exact fun hm => no (hr ▸ (improves_rename a.he r 0).mp hm)
    · intro s hs
      by_cases good : Improves g s (r 2)
      · exact Or.inr ⟨Or.inr rfl, hc s hs, good⟩
      · exact Or.inl (best_of_only ⟨hs, hc s hs, good⟩)
  have test : ChangePair P Q := by
    refine ⟨scene.occupied (by simp [c]) second, ?_, ?_, ?_⟩
    · intro joined
      have count := following_partner h.ordered h.general best.1 a.shape best.2.1 hq
        a.hx a.hi a.ha (profile_eq.mp joined)
      change 2 ≤ countAt (profile e r q) 0
      rwa [count_rename, hr]
    · intro other
      have ne : q (e 1) ≠ r 1 := fun eq => other (profile_eq.mpr eq)
      obtain ⟨k, old, away⟩ := change_departure h.ordered best a.shape a.hi a.ha ne
        a.hx a.hy (targets_ne r) hq gain
      obtain ⟨l, rfl⟩ := e.surjective k
      exact ⟨l, profile_eq.mpr old, fun eq => away (profile_eq.mp eq)⟩
    · intro pe qe
      refine exclude_BAABC_BABBC (y := r 2) h.ordered h.general best.1 a.shape best.2.1 hq
        e a.he ?_ ?_ a.hy (targets_ne r)
      · simpa only [hr] using profile_letters (a := 0) (b := 0) (c := 1) (d := 2) (f := 2)
          (s := p) (e := e) (r := r) pe
      · rcases qe with left | right
        · exact Or.inl (by simpa only [hr] using profile_letters (s := q) (e := e) (r := r) left)
        · exact Or.inr (by simpa only [hr] using profile_letters (s := q) (e := e) (r := r) right)
  exact checked c (change_mem a.first hz a.sorted.ties test) _ scene

end Ponds.FivePlayers.Final
