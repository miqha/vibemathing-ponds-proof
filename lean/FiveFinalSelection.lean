import FiveFinalEnumeration

/-! Transport of the minimum, of the incentives and of the common
weight comparison under the same two permutations. -/

namespace Ponds.FivePlayers.Final

open Finset Menus
open Menus.Rename (game profile)

variable {g : Game 5 3} {p q s : Profile} {e : Players} {r : Resources}
    {i : Player} {j : Resource}

def AllPairs (g : Game 5 3) : Prop := ∀ p, PinnedAnswer g 0 p → PairShape p

def Wide (g : Game 5 3) : Prop := ∀ j k, g.reward k < 2 * g.reward j

structure Selection (g : Game 5 3) (p q : Profile) (e : Players) (r : Resources) : Prop where
  obstruction : FinalObstruction g
  pairs : AllPairs g
  hp : PinnedAnswer g 0 p
  he : e 0 = 0
  hr : r 0 = 0
  sorted : Sorted (game e r g) (profile e r p) (profile e r q)

theorem select_pair (h : FinalObstruction g) (pairs : AllPairs g) (hp : PinnedAnswer g 0 p)
    (q : Profile) (hr : r 0 = 0) : ∃ e, Selection g p q e r := by
  obtain ⟨e, he, hs⟩ := sort_answers h.ordered p q hr
  exact ⟨e, h, pairs, hp, he, hr, hs⟩

theorem profile_eq : profile e r s i = j ↔ s (e i) = r j :=
  Equiv.symm_apply_eq r

theorem profile_letters {a b c d f : Resource} (hs : profile e r s = ![a,b,c,d,f]) :
    s ∘ e = ![r a,r b,r c,r d,r f] := by
  have he : s ∘ e = r ∘ profile e r s := by
    funext k
    simp [profile]
  rw [he, hs]
  funext k
  fin_cases k <;> rfl

theorem unique_weight (h : OrderedFailure g) (pairs : AllPairs g)
    (hs : PinnedAnswer g 0 s) (hi : i ≠ 0) (ha : s i = 0) :
    partnerWeight g 0 s = g.weight i 0 :=
  partnerWeight_eq g 0 s i hi ha (fun _ => unique_partner h hs (pairs _ hs) hi ha)

theorem best_of_only {x y : Resource} (h : Only g x y p) : BestPinnedAnswer g 0 x y p :=
  ⟨h.1, h.2.1, (le_of_not_gt h.2.2).trans (le_of_lt h.2.1)⟩

namespace Selection

variable (a : Selection g p q e r)
include a

theorem hx : r 1 ≠ 0 := a.hr ▸ r.injective.ne (by decide : (1 : Resource) ≠ 0)

theorem hy : r 2 ≠ 0 := a.hr ▸ r.injective.ne (by decide : (2 : Resource) ≠ 0)

theorem hi : e 1 ≠ 0 := a.he ▸ e.injective.ne (by decide : (1 : Player) ≠ 0)

theorem frame : PairGame (game e r g) := pair_game a.obstruction a.pairs a.he a.hr

theorem answerA : PinnedAnswer (game e r g) 0 (profile e r s) ↔ PinnedAnswer g 0 s := by
  rw [answer_rename a.he, a.hr]

theorem answerB : PinnedAnswer (game e r g) 1 (profile e r s) ↔ PinnedAnswer g (r 1) s :=
  answer_rename a.he r 1

theorem main : PinnedAnswer (game e r g) 0 (profile e r p) := a.answerA.mpr a.hp

theorem shape : PairShape p := a.pairs _ a.hp

theorem first : FirstPair (profile e r p) :=
  first_pair a.sorted a.main.1 (pair_rename e a.hr a.shape)

theorem ha : p (e 1) = 0 := (profile_eq.mp a.first.partner).trans a.hr

theorem win (hm : Improves g p (r 1)) : Improves (game e r g) (profile e r p) 1 :=
  (improves_rename a.he r 1).mpr hm

theorem minimum {test : Profile → Prop} (hmin : Minimal g test p) (dual : Prop)
    (cover : ∀ t, PinnedAnswer g 0 t → test t ∨ (dual ∧ Improves g t (r 1) ∧ Improves g t (r 2))) :
    ∀ t, PinnedAnswer (game e r g) 0 t → ∀ k, k ≠ 0 → t k = 0 →
      (game e r g).weight 1 0 ≤ (game e r g).weight k 0 ∨
      (dual ∧ Improves (game e r g) t 1 ∧ Improves (game e r g) t 2) := by
  intro t
  obtain ⟨s, rfl⟩ := Rename.profile_surjective e r t
  intro hs k hk hs0
  have old := a.answerA.mp hs
  rcases cover _ old with good | ⟨hd, u, v⟩
  · have le := hmin.2 s good
    have ne : e k ≠ 0 := a.he ▸ e.injective.ne hk
    have ha := (profile_eq.mp hs0).trans a.hr
    rw [unique_weight a.obstruction.ordered a.pairs a.hp a.hi a.ha,
      unique_weight a.obstruction.ordered a.pairs old ne ha] at le
    left
    change g.weight (e 1) (r 0) ≤ g.weight (e k) (r 0)
    rwa [a.hr]
  · exact Or.inr ⟨hd, (improves_rename a.he r 1).mpr u, (improves_rename a.he r 2).mpr v⟩

theorem common (hc : ∀ t, PinnedAnswer g 0 t → Improves g t (r 1)) :
    ∀ t, PinnedAnswer (game e r g) 0 t → Improves (game e r g) t 1 := by
  intro t
  obtain ⟨s, rfl⟩ := Rename.profile_surjective e r t
  exact fun hs => (improves_rename a.he r 1).mpr (hc s (a.answerA.mp hs))

theorem back (hb : ∀ t, PinnedAnswer g (r 1) t → Improves g t 0) :
    ∀ t, PinnedAnswer (game e r g) 1 t → Improves (game e r g) t 0 := by
  intro t
  obtain ⟨s, rfl⟩ := Rename.profile_surjective e r t
  intro hs
  rw [improves_rename a.he, a.hr]
  exact hb s (a.answerB.mp hs)

end Selection

theorem large_rename (e : Players) (r : Resources) (hw : Wide g) : Large (game e r g) univ :=
  fun j _ => hw (r j) (r 0)

theorem cross_rename (e : Players) (r : Resources) {x y : Resource} (h : ∃ k, p k = r x ∧ q k = r y) :
    ∃ k, profile e r p k = x ∧ profile e r q k = y := by
  obtain ⟨k, hk, hq⟩ := h
  obtain ⟨l, rfl⟩ := e.surjective k
  exact ⟨l, profile_eq.mpr hk, profile_eq.mpr hq⟩

theorem targets_ne (r : Resources) : r 1 ≠ r 2 :=
  r.injective.ne (by decide : (1 : Resource) ≠ 2)

end Ponds.FivePlayers.Final
