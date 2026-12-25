import FiveFinalWitnesses

/-! Interpretation of the asserted formulas in the final game. A nested
alternative can be a conjunction of disjunctions or a single disjunction.
The catalogue must agree on every literal used to establish a true branch. -/

namespace Ponds.FivePlayers.Final

open Menus Certificates
open Menus.FiveLog hiding Player Resource Profile Input initialAt initial_sound
open Menus.Log (lit)
open private align aligned from MenuCheck
open private of_not_neg from FiveMenuCheck

inductive Claim where
  | simple (rs : List Row)
  | choices (alts : List (List (List Row)))

def Claim.TrueAt (x : Point) : Claim → Prop
  | .simple rs => Positive x rs
  | .choices alts => Feasible x alts

private def alternative (db : Catalogue) (b : List (List Row)) (l : Lit) : Bool :=
  (!l.positive && Catalogue.matchesBranch db b l.atom) ||
    match b with
    | [rs] => Catalogue.simple db rs l
    | _ => false

private theorem alternative_sound (db : Catalogue) {b : List (List Row)} {l : Lit} {x : Point}
    (ok : alternative db b l = true) (hp : ∀ rs ∈ b, Positive x rs) :
    ¬ l.Holds (Catalogue.valuation db x) := by
  unfold alternative at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with ok | ok
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    intro hv
    simp only [Lit.Holds, ok.1, Bool.false_eq_true, if_false] at hv
    exact hv (Catalogue.branch_sound db ok.2 hp)
  · split at ok
    · exact Catalogue.simple_sound db ok (hp _ (List.mem_singleton_self _))
    · contradiction

def Claim.matchLit (db : Catalogue) (l : Lit) : Claim → Bool
  | .simple rs => Catalogue.simple db rs l.neg
  | .choices alts =>
      !l.positive && Catalogue.valid db l.atom &&
        align (alternative db) alts (Catalogue.terms db l.atom)

theorem Claim.sound (db : Catalogue) {x : Point} {claim : Claim} {l : Lit}
    (ok : claim.matchLit db l = true) (hp : claim.TrueAt x) :
    l.Holds (Catalogue.valuation db x) := by
  cases claim with
  | simple rs => exact of_not_neg (Catalogue.simple_sound db ok hp)
  | choices alts =>
    simp only [matchLit, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨b, hb, hpos⟩ := hp
    obtain ⟨t, ht, hmatch⟩ := (aligned ok.2).1 b hb
    simp only [Lit.Holds, ok.1.1, Bool.false_eq_true, if_false]
    exact fun hv => alternative_sound db hmatch hpos
      ((Catalogue.terms_value db x _ ok.1.2).mp hv _ ht)

inductive Premise (α : Type) where
  | law (a : Law)
  | witness (r : Restriction)
  | extra (a : α)

inductive Input (α : Type) where
  | forward (id arg : ℕ)
  | backward (id : ℕ)
  | source (code : ℕ) (p : Premise α)

structure Rules (α : Type) where
  scaled : Bool
  occupied : Finset Resource
  extra : α → Option Claim

variable {α : Type} (db : Catalogue) (rules : Rules α)

def Rules.claim : Premise α → Option Claim
  | .law a => if a.Valid then some (.simple (a.comparisons rules.scaled)) else none
  | .witness r => if admissible r then some (.choices (alternatives rules.occupied r)) else none
  | .extra a => rules.extra a

structure Satisfies (g : Game 5 3) : Prop where
  frame : Frame g
  large : Large g rules.occupied
  extra : ∀ a c, rules.extra a = some c → c.TrueAt (point g (unitValue rules.scaled))

variable {g : Game 5 3}

theorem Satisfies.claim {rules : Rules α} (h : Satisfies rules g) (p : Premise α) {c : Claim}
    (hc : rules.claim p = some c) : c.TrueAt (point g (unitValue rules.scaled)) := by
  cases p with
  | law a =>
    simp only [Rules.claim] at hc
    split at hc
    · rename_i ok
      cases hc
      exact law_sound g h.frame _ a ok
    · contradiction
  | witness r =>
    simp only [Rules.claim] at hc
    split at hc
    · rename_i ok
      cases hc
      exact witness_feasible h.frame _ h.large r ok
    · contradiction
  | extra a => exact h.extra a c hc

def read : Input α → Option Clause
  | .forward id arg =>
      if Catalogue.valid db id ∧ lit arg ∈ Catalogue.terms db id then
        some [⟨id, false⟩, lit arg] else none
  | .backward id =>
      if Catalogue.valid db id then
        some (⟨id, true⟩ :: (Catalogue.terms db id).map Lit.neg) else none
  | .source code p => do
      let c ← rules.claim p
      if c.matchLit db (lit code) then some [lit code] else none

theorem read_sound (h : Satisfies rules g) (input : Input α) {cl : Clause}
    (hc : read db rules input = some cl) :
    cl.Holds (Catalogue.valuation db (point g (unitValue rules.scaled))) := by
  let x := point g (unitValue rules.scaled)
  cases input with
  | forward id arg =>
    rw [read] at hc
    split at hc
    · rename_i ok
      cases hc
      by_cases hv : Catalogue.valuation db x id
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
          (Catalogue.terms_value db x _ ok.1).mp hv _ ok.2⟩
      · exact ⟨_, List.mem_cons_self, hv⟩
    · contradiction
  | backward id =>
    rw [read] at hc
    split at hc
    · rename_i ok
      cases hc
      by_cases hv : Catalogue.valuation db x id
      · exact ⟨_, List.mem_cons_self, hv⟩
      rw [Catalogue.terms_value db x _ ok] at hv
      push_neg at hv
      obtain ⟨l, hl, hn⟩ := hv
      refine ⟨l.neg, List.mem_cons_of_mem _ (List.mem_map_of_mem hl), ?_⟩
      cases l with
      | mk a s => cases s <;> simp [Lit.neg, Lit.Holds] at hn ⊢ <;> exact hn
    · contradiction
  | source code p =>
    rw [read] at hc
    obtain ⟨c, he, hc⟩ := Option.bind_eq_some.mp hc
    change (if c.matchLit db (lit code) then some [lit code] else none) = some cl at hc
    split at hc
    · rename_i ok
      cases hc
      exact ⟨_, List.mem_singleton_self _, Claim.sound db ok (h.claim p he)⟩
    · contradiction

def initialAt (part : ℕ → Array (Input α)) (i : ℕ) : Option Clause :=
  (part (i / 32))[i % 32]?.bind (read db rules)

theorem initial_sound {part : ℕ → Array (Input α)} (h : Satisfies rules g)
    (i : ℕ) (cl : Clause) (hc : initialAt db rules part i = some cl) :
    cl.Holds (Catalogue.valuation db (point g (unitValue rules.scaled))) := by
  unfold initialAt at hc
  obtain ⟨input, _, hi⟩ := Option.bind_eq_some.mp hc
  exact read_sound db rules h input hi

end Ponds.FivePlayers.Final
