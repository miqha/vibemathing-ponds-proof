import FiveFinalTables

/-! Exhaustive checks only involve the four free players' letters.
They check membership in the very lists used by the four replay libraries. -/

namespace Ponds.FivePlayers.Final

open Finset

abbrev leftPair : Profile := ![0,0,1,1,2]
abbrev rightPair : Profile := ![0,0,1,2,2]

def FirstPair (p : Profile) : Prop := p = leftPair ∨ p = rightPair

def Ties (p q : Profile) : Prop :=
  (p 2 = p 3 → q 2 ≤ q 3) ∧ (p 3 = p 4 → q 3 ≤ q 4)

def OppositePair (p q : Profile) : Prop :=
  PairShape q ∧ (∃ i, p i ≠ 1 ∧ q i = 1) ∧
  (q 1 = 0 → (∃ i, p i = 1 ∧ q i = 2) ∧ countAt p 1 ≤ countAt q 2)

def DuelPair (p q : Profile) : Prop :=
  Occupied univ q ∧ (∃ i, i ≠ 0 ∧ q i = 1) ∧ q 1 ≠ 1 ∧
  (q 1 = 0 → (∃ i, p i = 2 ∧ q i = 1) ∧ (∃ i, p i = 1 ∧ q i = 2)) ∧
  (p = leftPair → q ≠ ![1,2,0,1,2])

def ChangePair (p q : Profile) : Prop :=
  Occupied univ q ∧ (q 1 = 1 → 2 ≤ countAt q 0) ∧
  (q 1 ≠ 1 → ∃ i, p i = 2 ∧ q i ≠ 2) ∧
  (p = rightPair → ¬ (q = ![1,0,0,1,2] ∨ q = ![1,0,1,1,2]))

variable {g : Game 5 3} {p q : Profile}

private theorem repr_letters {x : Resource} (h : q 0 = x) :
    ![x,q 1,q 2,q 3,q 4] = q := by
  funext i
  fin_cases i
  · exact h.symm
  all_goals rfl

private theorem first_check : ∀ a b c d : Resource,
    a ≤ b → b ≤ c → c ≤ d → PairShape ![0,a,b,c,d] →
      FirstPair ![0,a,b,c,d] := by
  unfold PairShape FirstPair
  decide +kernel

theorem first_pair (hs : Sorted g p q) (hz : p 0 = 0) (hp : PairShape p) : FirstPair p := by
  have he := repr_letters hz
  have h := first_check _ _ _ _ (hs.first 1 2 (by decide) (by decide))
    (hs.first 2 3 (by decide) (by decide)) (hs.first 3 4 (by decide) (by decide))
    (by rw [he]; exact hp)
  rwa [he] at h

theorem FirstPair.partner (h : FirstPair p) : p 1 = 0 := by
  rcases h with rfl | rfl <;> rfl

theorem FirstPair.low (h : FirstPair p) : (⟨.low,p,p⟩ : Config) ∈ lowCases := by
  rcases h with rfl | rfl <;> decide +kernel

theorem FirstPair.solo (h : FirstPair p) : (⟨.solo,p,p⟩ : Config) ∈ returnCases := by
  rcases h with rfl | rfl <;> decide +kernel

theorem Sorted.ties (h : Sorted g p q) : Ties p q :=
  ⟨h.second 2 3 (by decide) (by decide), h.second 3 4 (by decide) (by decide)⟩

private theorem enumerate {xs : List Config} {stage : Stage} {x : Resource}
    {test : Profile → Profile → Prop}
    (left : ∀ a b c d : Resource, Ties leftPair ![x,a,b,c,d] →
      test leftPair ![x,a,b,c,d] → (⟨stage,leftPair,![x,a,b,c,d]⟩ : Config) ∈ xs)
    (right : ∀ a b c d : Resource, Ties rightPair ![x,a,b,c,d] →
      test rightPair ![x,a,b,c,d] → (⟨stage,rightPair,![x,a,b,c,d]⟩ : Config) ∈ xs)
    (hp : FirstPair p) (hz : q 0 = x) (ht : Ties p q) (hq : test p q) :
    (⟨stage,p,q⟩ : Config) ∈ xs := by
  have he := repr_letters hz
  rcases hp with rfl | rfl
  · rw [← he] at ht hq ⊢
    exact left _ _ _ _ ht hq
  · rw [← he] at ht hq ⊢
    exact right _ _ _ _ ht hq

theorem opposite_mem (hp : FirstPair p) (hz : q 0 = 0) (ht : Ties p q) (hq : OppositePair p q) :
    (⟨.opposite,p,q⟩ : Config) ∈ oppositeCases := by
  refine enumerate (test := OppositePair) ?_ ?_ hp hz ht hq
  all_goals
    unfold Ties OppositePair PairShape
    decide +kernel

theorem duel_mem (hp : FirstPair p) (hz : q 0 = 1) (ht : Ties p q) (hq : DuelPair p q) :
    (⟨.duel,p,q⟩ : Config) ∈ returnCases := by
  refine enumerate (test := DuelPair) ?_ ?_ hp hz ht hq
  all_goals
    unfold Ties DuelPair
    decide +kernel

theorem change_mem (hp : FirstPair p) (hz : q 0 = 1) (ht : Ties p q) (hq : ChangePair p q) :
    (⟨.change,p,q⟩ : Config) ∈ changeCases := by
  refine enumerate (test := ChangePair) ?_ ?_ hp hz ht hq
  all_goals
    unfold Ties ChangePair
    decide +kernel

end Ponds.FivePlayers.Final
