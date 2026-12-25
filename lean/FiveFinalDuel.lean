import FiveFinalMoves

/-! A disjunction over the eight moves by free players implements the
antecedent "if the four free players are stable". In the return cases
the two restricted existence requirements use only actions A,B for
zero. The move of zero is listed last in these certificates. -/

namespace Ponds.FivePlayers.Final

open Finset Menus FourPlayersLog
open Menus.FiveLog hiding Player Resource Profile

variable {g : Game 5 3} {s : Profile} {c : Config} {i : Player} {j : Resource}

def freeMoves (s : Profile) : List Row :=
  ((deviations allMenus s).filter fun ij => decide (ij.1 ≠ 0)).map fun ij => gain s ij.1 ij.2

theorem pinned_of_no_move (g : Game 5 3) (s : Profile)
    (none : ¬ Positive (point g 1) (freeMoves s)) : PinnedAnswer g (s 0) s := by
  refine ⟨rfl, ?_⟩
  intro i hi j hj
  apply le_of_not_gt
  intro hm
  exact none ⟨gain s i j, List.mem_map.mpr ⟨(i,j), List.mem_filter.mpr
    ⟨mem_deviations.mpr ⟨mem_univ _, hj⟩, decide_eq_true hi⟩, rfl⟩, win g 1 hj hm⟩

def whenStable (s : Profile) (alts : List (List (List Row))) : Claim :=
  .choices ([freeMoves s] :: alts)

theorem when_stable (g : Game 5 3) {alts : List (List (List Row))}
    (proof : PinnedAnswer g (s 0) s → Feasible (point g 1) alts) :
    (whenStable s alts).TrueAt (point g 1) := by
  by_cases hm : Positive (point g 1) (freeMoves s)
  · exact ⟨_, List.mem_cons_self, by simpa using hm⟩
  obtain ⟨b, hb, hp⟩ := proof (pinned_of_no_move g s hm)
  exact ⟨_, List.mem_cons_of_mem _ hb, hp⟩

def ifPinned (s : Profile) (r : Row) : Claim := whenStable s [[[r]]]

theorem if_pinned (g : Game 5 3) {r : Row}
    (proof : PinnedAnswer g (s 0) s → 0 < r.eval (point g 1)) :
    (ifPinned s r).TrueAt (point g 1) := by
  apply when_stable
  intro hp
  exact ⟨_, List.mem_singleton_self _, by simpa [Positive] using proof hp⟩

def ifImproves (s : Profile) (j : Resource) (r : Row) : Claim :=
  whenStable s [[[opposite (gain s 0 j)]], [[r]]]

theorem if_improves (h : Frame g) (hj : j ≠ s 0) {r : Row}
    (proof : PinnedAnswer g (s 0) s → Improves g s j → 0 < r.eval (point g 1)) :
    (ifImproves s j r).TrueAt (point g 1) := by
  apply when_stable
  intro hp
  rcases le_or_gt (g.deviationPayoff s 0 j) (g.payoff s 0) with le | lt
  · exact ⟨_, List.mem_cons_self, by simpa [Positive] using lose g 1 h.general hj le⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
      by simpa [Positive] using proof hp lt⟩

/-- Conditions ruling out a pinned answer. The third alternative on A
uses the previous low-prize branch with the same partner. -/
def Forbidden (c : Config) (s : Profile) : Prop :=
  (s 0 = 0 ∧ (countAt s 0 ≠ 2 ∨ countAt s 1 = 0 ∨ countAt s 2 = 0 ∨
    (c.stage = .low ∧ countAt c.p 1 = 2 ∧ s 1 = 0 ∧ countAt s 1 = 1))) ∨
  (c.stage = .solo ∧ s 0 = 1 ∧ (s 1 ≠ 2 ∨ ∃ i, i ≠ 0 ∧ s i = 1))

instance (c : Config) (s : Profile) : Decidable (Forbidden c s) := by
  unfold Forbidden
  infer_instance

theorem forbidden_free (h : Scene c g) (bad : Forbidden c s) :
    Positive (point g 1) (freeMoves s) := by
  by_contra no
  have hp := pinned_of_no_move g s no
  rcases bad with ⟨hz, bad⟩ | ⟨solo, hz, bad⟩
  · rw [hz] at hp
    obtain ⟨two, others⟩ := h.pairs s hp
    rcases bad with wrong | empty | empty | ⟨low, hc, h₁, hb⟩
    · exact wrong two
    · omega
    · omega
    · exact h.previous low hc s h₁ hb hp
  · rw [hz] at hp
    obtain ⟨alone, first, _⟩ := h.alone solo s hp
    rcases bad with wrong | ⟨i, hi, hb⟩
    · exact wrong first
    · exact alone i hi hb

def AllowedB (c : Config) (s : Profile) : Prop :=
  c.stage ≠ .solo ∨ (s 1 = 2 ∧ ∀ i, i ≠ 0 → s i ≠ 1)

instance (c : Config) (s : Profile) : Decidable (AllowedB c s) := by
  unfold AllowedB
  infer_instance

def answerBranches (c : Config) : List (List (List Row)) :=
  let fixed := Function.update allMenus 0 {1}
  ((selected univ fixed).filter fun s => decide (AllowedB c s)).map fun s =>
    (deviations fixed s).map fun ij => [opposite (gain s ij.1 ij.2)]

theorem answer_feasible (h : Scene c g) (ret : c.returns) :
    Feasible (point g 1) (answerBranches c) := by
  have high : c.stage ≠ .low := by rcases ret with a | a <;> simp [a]
  have wide : Large g univ := by simpa [Config.zone, high] using h.large
  obtain ⟨s, w, occ⟩ := witness_exists h.toFrame wide (.pin 0 1) trivial
  have pin : PinnedAnswer g 1 s := (pinnedAnswer_iff_restrictedNash g 1 s).mpr
    ⟨w.allowed, fun i k hk hne => (w.stay i k hk hne).le⟩
  have good : AllowedB c s := by
    by_cases hs : c.stage = .solo
    · have ha := h.alone hs s pin
      exact .inr ⟨ha.2.1, ha.1⟩
    · exact .inl hs
  refine ⟨_, List.mem_map.mpr ⟨s, List.mem_filter.mpr
    ⟨mem_selected w occ, decide_eq_true good⟩, rfl⟩, ?_⟩
  intro rs hrs
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp hrs
  obtain ⟨hj, hn⟩ := mem_deviations.mp hij
  have lt := gain_negative g hn (w.stay i j hj hn)
  exact ⟨_, List.mem_singleton_self _, by simpa [opposite] using lt⟩

def lastZero (M : Menu 5) (s : Profile) : List (Player × Resource) :=
  let moves := deviations M s
  (moves.filter fun ij => decide (ij.1 ≠ 0)) ++ (moves.filter fun ij => decide (ij.1 = 0))

def deleteBranches (i : Player) (j : Resource) : List (List (List Row)) :=
  let M := cut (cut allMenus 0 2) i j
  (selected univ M).map fun s => (lastZero M s).map fun ij => [opposite (gain s ij.1 ij.2)]

theorem delete_feasible (h : Scene c g) (ret : c.returns) (hi : i ≠ 0) (j : Resource) :
    Feasible (point g 1) (deleteBranches i j) := by
  have high : c.stage ≠ .low := by rcases ret with a | a <;> simp [a]
  have wide : Large g univ := by simpa [Config.zone, high] using h.large
  obtain ⟨s, w, occ⟩ := witness_exists h.toFrame wide (.double 0 2 i j) hi.symm
  refine ⟨_, List.mem_map.mpr ⟨s, mem_selected w occ, rfl⟩, ?_⟩
  intro rs hrs
  obtain ⟨⟨t, k⟩, htk, rfl⟩ := List.mem_map.mp hrs
  have hm := (List.mem_append.mp htk).elim (fun h => (List.mem_filter.mp h).1)
    (fun h => (List.mem_filter.mp h).1)
  obtain ⟨hk, hn⟩ := mem_deviations.mp hm
  have lt := gain_negative g hn (w.stay t k hk hn)
  exact ⟨_, List.mem_singleton_self _, by simpa [opposite] using lt⟩

end Ponds.FivePlayers.Final
