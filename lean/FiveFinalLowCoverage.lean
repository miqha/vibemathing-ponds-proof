import FiveFinalSelection

/-! First exclude a minimum with one player on B. In the remaining
case an answer with the same partner would itself be such a minimum. -/

namespace Ponds.FivePlayers.Final

open Finset Menus
open Menus.Rename (game profile)

variable {g : Game 5 3} {p : Profile}

private theorem low_exclusion (checked : ∀ c ∈ lowCases, Excluded c)
    (h : FinalObstruction g) (pairs : AllPairs g) (low : LowPrize g)
    (hmin : Minimal g (PinnedAnswer g 0) p)
    (previous : countAt p 1 = 2 →
      ∀ t, Minimal g (PinnedAnswer g 0) t → countAt t 1 = 1 → False) : False := by
  let r : Resources := Equiv.refl _
  obtain ⟨e, a⟩ := select_pair h pairs hmin.1 p (show r 0 = 0 from rfl)
  let P := profile e r p
  let c : Config := ⟨.low,P,P⟩
  have move := low.2.2.1 p hmin.1
  have best : BestPinnedAnswer g 0 (r 1) (r 2) p := best_of_only ⟨hmin.1, move⟩
  have high : Large (game e r g) c.zone := by
    intro j hj
    change j ∈ ({0,1} : Finset Resource) at hj
    simp only [mem_insert, mem_singleton] at hj
    change g.reward 0 < 2 * g.reward j
    rcases hj with rfl | rfl
    · linarith only [g.reward_pos 0]
    · exact low.2.1
  apply checked c a.first.low (game e r g)
  refine ⟨a.frame, a.sorted, a.main, a.first.partner, a.win move.1, high,
    fun _ => lt_of_le_of_ne low.1 (h.general.halves 2 0 (by decide)),
    fun _ => (best_rename a.he a.hr best).2.2, by simp [c], by simp [c, Config.dual],
    by simp [c, Config.dual], a.minimum hmin c.dual (fun _ hs => .inl hs), ?_,
    by simp [c, Config.returns], by simp [c, Config.returns], by simp [c]⟩
  intro _ size t
  obtain ⟨s, rfl⟩ := Rename.profile_surjective e r t
  intro hs small ans
  have old := a.answerA.mp ans
  have ha := (profile_eq.mp hs).trans a.hr
  have eq : partnerWeight g 0 s = partnerWeight g 0 p :=
    (unique_weight h.ordered pairs old a.hi ha).trans
      (unique_weight h.ordered pairs hmin.1 a.hi a.ha).symm
  have same : Minimal g (PinnedAnswer g 0) s :=
    ⟨old, fun q hq => eq.trans_le (hmin.2 q hq)⟩
  exact previous ((count_rename e r p 1).symm.trans size) s same
    ((count_rename e r s 1).symm.trans small)

theorem low_covered (checked : ∀ c ∈ lowCases, Excluded c)
    (h : FinalObstruction g) (pairs : AllPairs g) (low : LowPrize g) : False := by
  obtain ⟨p, hp⟩ := low.2.2.2
  apply low_exclusion checked h pairs low hp
  intro _ t ht size
  exact low_exclusion checked h pairs low ht (fun h2 => by omega)

end Ponds.FivePlayers.Final
