import FiveFinalDuel

/-! Indexed assertions used by the low, opposite, change, duel and solo
certificates. Guards are checked for every assertion used in the replay. -/

namespace Ponds.FivePlayers.Final

open Finset FourPlayersLog
open Menus.FiveLog hiding Player Resource Profile

inductive Fact where
  | order (i k : Player)
  | large (j : Resource)
  | low
  | prizeBC
  | smallA
  | smallB
  | move (s : Profile) (j : Resource)
  | stay (s : Profile) (i : Player) (j : Resource)
  | best
  | free (s : Profile)
  | minimum (s : Profile) (i : Player)
  | dualMinimum (s : Profile) (i : Player)
  | light (s : Profile) (j : Resource)
  | outbid (s : Profile) (i : Player) (j : Resource)
  | odds (s : Profile) (i : Player) (j : Resource)
  | common (s : Profile)
  | firstWeight
  | firstLoad
  | conditionalWeight (s : Profile) (i : Player) (j : Resource)
  | conditionalLoad (s : Profile) (i : Player) (j : Resource)
  | partner (s : Profile) (i : Player)
  | bound (s : Profile) (i : Player) (strong : Bool)
  | alone (s : Profile)
  | returning (s : Profile) (i : Player)
  | returnLoad (s : Profile)
  | answer
  | delete (i : Player) (j : Resource)

def Fact.Valid (c : Config) : Fact → Prop
  | .order i k => (i ≠ 0 ∧ i < k ∧ c.p i = c.p k ∧ c.q i = c.q k) ∨
      (c.stage = .solo ∧ i = 1 ∧ k ≠ 0 ∧ k ≠ 1)
  | .large j => j ∈ c.zone
  | .low | .prizeBC => c.stage = .low
  | .smallA | .firstWeight => True
  | .smallB | .firstLoad => (users c.p 1).Nonempty
  | .move s j => j ≠ s 0 ∧ ((s = c.p ∧ j = 1) ∨ (c.dual ∧ s = c.q ∧ j = 2))
  | .stay s i j => j ≠ s i ∧
      ((s = c.p ∧ (i ≠ 0 ∨ (c.stage = .opposite ∧ j = 2))) ∨
       (s = c.q ∧ (c.dual ∨ c.stage = .duel) ∧
          (i ≠ 0 ∨ (c.dual ∧ j = if c.q 0 = 0 then 1 else 0))))
  | .best => ¬ c.returns
  | .free s => Forbidden c s
  | .minimum s i => s 0 = 0 ∧ i ≠ 0 ∧ s i = 0 ∧ i ≠ 1 ∧ ¬ c.dual
  | .dualMinimum s i => s 0 = 0 ∧ i ≠ 0 ∧ s i = 0 ∧ i ≠ 1
  | .light s j => s 0 = 0 ∧ countAt s 0 = 2 ∧ j ≠ 0 ∧ (users s j).Nonempty
  | .outbid s i j =>
      (s i = 0 ∨ s i = 1) ∧ j ≠ s i ∧ users s (s i) = {i} ∧ (users s j).Nonempty
  | .odds s i j => j ≠ s i ∧ (s i = 0 ∨ j = 0) ∧
      (opponents s i (s i)).Nonempty ∧ (opponents s i j).Nonempty
  | .common s => (s 0 = 0 ∧ (c.returns ∨ c.stage = .change)) ∨ (s 0 = 1 ∧ c.returns)
  | .conditionalWeight s i j => s 0 = 0 ∧ i ≠ 0 ∧ s i = 0 ∧ j ≠ 0
  | .conditionalLoad s i j => s 0 = 0 ∧ i ≠ 0 ∧ s i = 0 ∧ j ≠ 0 ∧ (users s j).Nonempty
  | .partner s i => s 0 = 0 ∧ i ≠ 0 ∧ s i = 0 ∧ c.returns
  | .bound s i _ => s 0 = 0 ∧ i ≠ 0 ∧ s i = 0 ∧ c.returns ∧ (users s 1).Nonempty
  | .alone s => c.stage = .solo ∧ s 0 = 1 ∧ (users s 0).Nonempty
  | .returning s i => c.returns ∧ s 0 = 1 ∧ i ≠ 0 ∧ s i = 1
  | .returnLoad s => c.returns ∧ s 0 = 1 ∧ (users s 0).Nonempty
  | .answer => c.returns
  | .delete i _ => c.returns ∧ i ≠ 0

instance (c : Config) (f : Fact) : Decidable (f.Valid c) := by
  cases f <;> unfold Fact.Valid <;> infer_instance

def Fact.claim (c : Config) : Fact → Claim
  | .order i k => .simple [weight 0 i - weight 0 k]
  | .large j => .simple [halfGap j]
  | .low => .simple [opposite (halfGap 2)]
  | .prizeBC => .simple [prize 1 - prize 2]
  | .smallA => .simple [unitRow - (load 0 {0, 1} - weight 0 0)]
  | .smallB => .simple [weight 1 0 - load 1 (users c.p 1)]
  | .move s j => .simple [gain s 0 j]
  | .stay s i j => .simple [opposite (gain s i j)]
  | .best => .simple [gain c.p 0 1 - gain c.p 0 2]
  | .free s => .simple (freeMoves s)
  | .minimum s i => ifPinned s (weight 0 i - weight 0 1)
  | .dualMinimum s i =>
      whenStable s [[[gain s 0 1], [gain s 0 2]], [[weight 0 i - weight 0 1]]]
  | .light s j => .simple [opposite (gain s 0 j), weight j 0 - load j (users s j)]
  | .outbid s i j => .simple (outbidRows s i j)
  | .odds s i j => .simple (oddsRows s i j)
  | .common s => ifPinned s (gain s 0 (if s 0 = 0 then 1 else 0))
  | .firstWeight => .simple [weightBound 1 1]
  | .firstLoad => .simple [loadBound c.p 1 1 false]
  | .conditionalWeight s i j => ifImproves s j (weightBound i j)
  | .conditionalLoad s i j => ifImproves s j (loadBound s i j true)
  | .partner s i => ifPinned s (weightBound i 1)
  | .bound s i strong => ifPinned s (loadBound s i 1 strong)
  | .alone s => ifPinned s (weight 0 1 - load 0 (users s 0))
  | .returning s i => ifPinned s (rel 1 i - rel 0 i)
  | .returnLoad s => ifPinned s (reverseLoad s)
  | .answer => .choices (answerBranches c)
  | .delete i j => .choices (deleteBranches i j)

def sceneRules (c : Config) : Rules Fact where
  scaled := false
  occupied := c.zone
  extra f := if f.Valid c then some (f.claim c) else none

end Ponds.FivePlayers.Final
