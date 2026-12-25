import FiveFinalFacts

namespace Ponds.FivePlayers.Final

open Finset FourPlayersLog Certificates.PackedRows.Row
open Menus.FiveLog hiding Player Resource Profile
open private log2_lt from FourPlayersManyLog

variable {g : Game 5 3} {s : Profile} {c : Config} {i k : Player} {j : Resource}

private theorem Scene.order (h : Scene c g) (ho : (Fact.order i k).Valid c) :
    g.weight k 0 < g.weight i 0 := by
  rcases ho with ⟨hi, lt, a, b⟩ | ⟨solo, rfl, hk, hn⟩
  · exact h.sorted.last i k hi lt a b
  · obtain ⟨q, hq⟩ := responses_of_pins h.pin 1
    exact (h.alone solo q hq).2.2.2 k hk hn

private theorem Scene.move_positive (h : Scene c g) (ok : (Fact.move s j).Valid c) :
    0 < eval (point g 1) (gain s 0 j) := by
  obtain ⟨hne, branches⟩ := ok
  apply win g _ hne
  rcases branches with ⟨rfl, rfl⟩ | ⟨dual, rfl, rfl⟩
  · exact h.move
  · exact (h.switch dual).1

private theorem Scene.loss (h : Scene c g) (ok : (Fact.stay s i j).Valid c) :
    0 < eval (point g 1) (opposite (gain s i j)) := by
  obtain ⟨hne, branches⟩ := ok
  apply lose g _ h.general hne
  rcases branches with ⟨rfl, hi⟩ | ⟨rfl, sec, hi⟩
  · by_cases hz : i = 0
    · subst i
      obtain ⟨opp, rfl⟩ := hi.resolve_left (by simp)
      exact le_of_not_gt (h.only opp)
    · exact h.main.2 i hz j hne
  · by_cases hz : i = 0
    · subst i
      obtain ⟨dual, rfl⟩ := hi.resolve_left (by simp)
      exact le_of_not_gt (h.switch dual).2
    · exact (h.second sec).2 i hz j hne

private theorem dual_minimum (h : Scene c g) (ok : (Fact.dualMinimum s i).Valid c) :
    ((Fact.dualMinimum s i).claim c).TrueAt (point g 1) := by
  obtain ⟨hz, hi, ha, hne⟩ := ok
  rw [Fact.claim]
  apply when_stable
  intro hp
  rw [hz] at hp
  rcases h.minimal hp hi ha hne with lt | ⟨_, hb, hc⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
    simpa [Positive] using log2_lt (g.weight_pos 1 0) lt
  · refine ⟨_, List.mem_cons_self, ?_⟩
    have x := win g 1 (by rw [hz]; decide : (1 : Resource) ≠ s 0) hb
    have y := win g 1 (by rw [hz]; decide : (2 : Resource) ≠ s 0) hc
    intro rs hrs
    rcases List.mem_cons.mp hrs with rfl | last
    · exact ⟨_, List.mem_singleton_self _, x⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨_, List.mem_singleton_self _, y⟩

private theorem common_move (h : Scene c g) (ok : (Fact.common s).Valid c) :
    ((Fact.common s).claim c).TrueAt (point g 1) := by
  rw [Fact.claim]
  apply if_pinned
  intro hp
  rcases ok with ⟨hz, hc⟩ | ⟨hz, hc⟩
  · rw [hz] at hp
    rw [if_pos hz]
    exact win g _ (by rw [hz]; decide) (h.common hc s hp)
  · rw [hz] at hp
    rw [if_neg (by rw [hz]; decide)]
    exact win g _ (by rw [hz]; decide) (h.back hc s hp)

theorem fact_sound (h : Scene c g) (f : Fact) (ok : f.Valid c) :
    (f.claim c).TrueAt (point g 1) := by
  cases f with
  | order i k =>
    simpa [Fact.claim, Claim.TrueAt, Positive] using log2_lt (g.weight_pos k 0) (h.order ok)
  | large j => exact ⟨_, List.mem_singleton_self _, half_gap g (h.large j ok)⟩
  | low => exact ⟨_, List.mem_singleton_self _, low_gap h ok⟩
  | prizeBC =>
    have hl := h.low ok
    have hb := h.large 1 (by unfold Config.zone; split <;> simp)
    have lt : g.reward 2 < g.reward 1 := by linarith only [hl, hb]
    simpa [Fact.claim, Claim.TrueAt, Positive] using log2_lt (g.reward_pos 2) lt
  | smallA => exact ⟨_, List.mem_singleton_self _, small_a h.toFrame⟩
  | smallB =>
    have high := first_above_half h.toFrame h.main.1 (h.pairs c.p h.main).1
    exact ⟨_, List.mem_singleton_self _, dominates h.toFrame (high.trans h.move) ok⟩
  | move s j => exact ⟨_, List.mem_singleton_self _, h.move_positive ok⟩
  | stay s i j => exact ⟨_, List.mem_singleton_self _, h.loss ok⟩
  | best =>
    exact ⟨_, List.mem_singleton_self _, best_gain h.toFrame 1 (s := c.p) ⟨h.main, h.move, h.best ok⟩⟩
  | free s => exact forbidden_free h ok
  | minimum s i =>
    obtain ⟨hz, hi, ha, hne, simple⟩ := ok
    rw [Fact.claim]
    apply if_pinned
    intro hp
    rw [hz] at hp
    have lt := (h.minimal hp hi ha hne).resolve_right (fun ht => simple ht.1)
    rw [eval_sub, point_weight, point_weight, sub_pos]
    exact log2_lt (g.weight_pos 1 0) lt
  | dualMinimum s i => exact dual_minimum h ok
  | light s j =>
    obtain ⟨ha, hc, hj, ne⟩ := ok
    exact light_target h.toFrame ha hc hj ne
  | outbid s i j =>
    obtain ⟨ha, hj, alone, ne⟩ := ok
    exact outbid h ha hj alone ne
  | odds s i j =>
    obtain ⟨hj, top, here, there⟩ := ok
    exact odds h.toFrame hj top here there
  | common s => exact common_move h ok
  | firstWeight =>
    exact ⟨_, List.mem_singleton_self _,
      weight_bound h.toPairGame h.main (by decide : (1 : Player) ≠ 0) h.first (by decide) h.move⟩
  | firstLoad =>
    exact ⟨_, List.mem_singleton_self _,
      load_bound h.toPairGame h.main (by decide : (1 : Player) ≠ 0) h.first (by decide) h.move ok false⟩
  | conditionalWeight s i j =>
    obtain ⟨hz, hi, ha, hj⟩ := ok
    rw [Fact.claim]
    apply if_improves h.toFrame (by rwa [hz])
    intro hp move
    rw [hz] at hp
    exact weight_bound h.toPairGame hp hi ha hj move
  | conditionalLoad s i j =>
    obtain ⟨hz, hi, ha, hj, ne⟩ := ok
    rw [Fact.claim]
    apply if_improves h.toFrame (by rwa [hz])
    intro hp move
    rw [hz] at hp
    exact load_bound h.toPairGame hp hi ha hj move ne true
  | partner s i =>
    obtain ⟨hz, hi, ha, ret⟩ := ok
    rw [Fact.claim]
    apply if_pinned
    intro hp
    rw [hz] at hp
    exact weight_bound h.toPairGame hp hi ha (by decide) (h.common (.inl ret) s hp)
  | bound s i strong =>
    obtain ⟨hz, hi, ha, ret, ne⟩ := ok
    rw [Fact.claim]
    apply if_pinned
    intro hp
    rw [hz] at hp
    exact load_bound h.toPairGame hp hi ha (by decide) (h.common (.inl ret) s hp) ne strong
  | alone s =>
    obtain ⟨solo, hz, ne⟩ := ok
    rw [Fact.claim]
    apply if_pinned
    intro hp
    rw [hz] at hp
    rw [eval_sub, point_weight, point_load g 1 0 ne, sub_pos]
    exact log2_lt (mass_pos g 0 ne) (h.alone solo s hp).2.2.1
  | returning s i =>
    obtain ⟨ret, hz, hi, hb⟩ := ok
    rw [Fact.claim]
    apply if_pinned
    intro hp
    rw [hz] at hp
    exact return_weight h.toPairGame hp (h.back ret s hp) hi hb
  | returnLoad s =>
    obtain ⟨ret, hz, ne⟩ := ok
    rw [Fact.claim]
    apply if_pinned
    intro hp
    rw [hz] at hp
    exact return_load g hz (h.back ret s hp) ne
  | answer => exact answer_feasible h ok
  | delete i j =>
    obtain ⟨ret, hi⟩ := ok
    exact delete_feasible h ret hi j

theorem scene_satisfies (h : Scene c g) : Satisfies (sceneRules c) g := by
  refine ⟨h.toFrame, h.large, ?_⟩
  intro f claim hc
  change (if f.Valid c then some (f.claim c) else none) = some claim at hc
  split at hc
  · rename_i ok
    cases hc
    exact fact_sound h f ok
  · contradiction

def Excluded (c : Config) : Prop := ∀ g, Scene c g → False

end Ponds.FivePlayers.Final
