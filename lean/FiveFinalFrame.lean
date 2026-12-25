import FivePlayersReduction
import MenuSymmetry

/-! Relabel a proposed obstruction once for both answers. The maximal
resource and player keep label zero. No order between resources 1 and 2
or between free players in different groups is assumed after relabelling. -/

namespace Ponds.FivePlayers.Final

open Finset Menus

abbrev Player := Fin 5
abbrev Resource := Fin 3
abbrev allMenus : Menu 5 := fun _ => univ
abbrev Players := Equiv.Perm Player
abbrev Resources := Equiv.Perm Resource

structure Frame (g : Game 5 3) : Prop where
  failure : ¬ g.HasNash
  general : g.GeneralPosition 0
  pin : Pins g 0 allMenus
  two : TwoCuts g 0 allMenus
  prize : ∀ j, j ≠ 0 → g.reward j < g.reward 0
  weight : ∀ i, i ≠ 0 → g.weight i 0 < g.weight 0 0

variable {g : Game 5 3} {p q : Profile} {e : Players} {r : Resources}

theorem frame_rename (h : FinalObstruction g) (he : e 0 = 0) (hr : r 0 = 0) :
    Frame (Rename.game e r g) := by
  have hm : Rename.menu e r allMenus = allMenus := by
    funext i
    ext j
    rw [Rename.mem_menu]
    simp [allMenus]
  have no : ¬ g.HasRestrictedNash 0 allMenus :=
    fun ⟨s, hs⟩ => h.ordered.1 ⟨s, (g.restrictedNash_zero_fullMenu s).mp hs⟩
  refine ⟨?_, Rename.general e r g 0 h.general, ?_, ?_, ?_, ?_⟩
  · have hn := Rename.failure e r g 0 no
    rw [hm] at hn
    rintro ⟨s, hs⟩
    exact hn ⟨s, ((Rename.game e r g).restrictedNash_zero_fullMenu s).mpr hs⟩
  · intro i j _
    have hw := Rename.witness e r g 0 (h.pin (e i) (r j) (mem_univ _))
    rw [Rename.menu_pin, hm] at hw
    exact hw
  · intro i _ k _ hne a b
    have hw := Rename.witness e r g 0 (h.two (e i) (mem_full.mpr rfl)
        (e k) (mem_full.mpr rfl) (e.injective.ne hne) (r a) (r b))
    rw [Rename.menu_cut, Rename.menu_cut, hm] at hw
    exact hw
  · intro j hj
    have hn : r j ≠ 0 := hr ▸ r.injective.ne hj
    change g.reward (r j) < g.reward (r 0)
    rw [hr]
    exact h.ordered.2.1 (Fin.pos_of_ne_zero hn)
  · intro i hi
    have hn : e i ≠ 0 := he ▸ e.injective.ne hi
    change g.weight (e i) (r 0) < g.weight (e 0) (r 0)
    rw [hr, he]
    exact h.ordered.2.2.1 (Fin.pos_of_ne_zero hn)

theorem payoff_rename (e : Players) (r : Resources) (g : Game 5 3) (p : Profile) (i : Player) :
    (Rename.game e r g).payoff (Rename.profile e r p) i = g.payoff p (e i) := by
  simpa [Game.backgroundPayoff, Game.payoff] using Rename.payoff e r g 0 p i

theorem deviation_rename (e : Players) (r : Resources) (g : Game 5 3) (p : Profile)
    (i : Player) (j : Resource) :
    (Rename.game e r g).deviationPayoff (Rename.profile e r p) i j =
      g.deviationPayoff p (e i) (r j) := by
  simpa [Game.backgroundDeviationPayoff, Game.deviationPayoff] using Rename.deviation e r g 0 p i j

theorem answer_rename (he : e 0 = 0) (r : Resources) (j : Resource) :
    PinnedAnswer (Rename.game e r g) j (Rename.profile e r p) ↔ PinnedAnswer g (r j) p := by
  constructor
  · rintro ⟨hz, stay⟩
    refine ⟨by simpa [Rename.profile, he, Equiv.symm_apply_eq] using hz, ?_⟩
    intro k hk a ha
    obtain ⟨i, rfl⟩ := e.surjective k
    obtain ⟨b, rfl⟩ := r.surjective a
    rw [← payoff_rename e r, ← deviation_rename e r]
    exact stay i (by rintro rfl; exact hk he) b
      (fun h => ha (by rw [h]; simp [Rename.profile]))
  · rintro ⟨hz, stay⟩
    refine ⟨by simp [Rename.profile, he, hz], ?_⟩
    intro i hi b hb
    rw [payoff_rename, deviation_rename]
    exact stay (e i) (he ▸ e.injective.ne hi) (r b) (fun h => hb (by simp [Rename.profile, ← h]))

theorem improves_rename (he : e 0 = 0) (r : Resources) (j : Resource) :
    Improves (Rename.game e r g) (Rename.profile e r p) j ↔ Improves g p (r j) := by
  rw [Improves, payoff_rename, deviation_rename, he, Improves]

theorem count_rename (e : Players) (r : Resources) (p : Profile) (j : Resource) :
    countAt (Rename.profile e r p) j = countAt p (r j) := by
  have he : (univ.filter fun i => Rename.profile e r p i = j).map e.toEmbedding =
      univ.filter fun i => p i = r j := by
    ext i
    simp [Rename.profile, Equiv.symm_apply_eq]
  unfold countAt
  rw [← he, card_map]

/-- First the letter in P, then the letter in Q, then decreasing A-weight.
For a single answer use Q = P. -/
structure Sorted (g : Game 5 3) (p q : Profile) : Prop where
  first : ∀ i k, i ≠ 0 → i < k → p i ≤ p k
  second : ∀ i k, i ≠ 0 → i < k → p i = p k → q i ≤ q k
  last : ∀ i k, i ≠ 0 → i < k → p i = p k → q i = q k → g.weight k 0 < g.weight i 0

theorem sort_answers (h : OrderedFailure g) (p q : Profile) (hr : r 0 = 0) :
    ∃ e : Players, e 0 = 0 ∧
      Sorted (Rename.game e r g) (Rename.profile e r p) (Rename.profile e r q) := by
  let key (i : Player) : ℕ := if i = 0 then 0
    else 1 + 15 * (r.symm (p i)).val + 5 * (r.symm (q i)).val + i.val
  let e := Tuple.sort key
  have mon : Monotone (key ∘ e) := Tuple.monotone_sort key
  have he : e 0 = 0 := by
    have le := mon (Fin.zero_le (e.symm 0))
    simp only [Function.comp_apply, Equiv.apply_symm_apply, key, if_pos] at le
    by_contra hn
    rw [if_neg hn] at le
    omega
  have cmp (i k : Player) (hi : i ≠ 0) (hik : i < k) :
      15 * (Rename.profile e r p i).val + 5 * (Rename.profile e r q i).val + (e i).val ≤
      15 * (Rename.profile e r p k).val + 5 * (Rename.profile e r q k).val + (e k).val := by
    have hk : k ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hik).ne'
    have h₁ : e i ≠ 0 := he ▸ e.injective.ne hi
    have h₂ : e k ≠ 0 := he ▸ e.injective.ne hk
    have le := mon hik.le
    simp only [Function.comp_apply, key, if_neg h₁, if_neg h₂] at le
    unfold Rename.profile
    omega
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro i k hi hik
    have hc := cmp i k hi hik
    omega
  · intro i k hi hik hs
    have hc := cmp i k hi hik
    rw [hs] at hc
    omega
  · intro i k hi hik hs ht
    have hc := cmp i k hi hik
    rw [hs, ht] at hc
    have hn := e.injective.ne hik.ne
    have lt : e i < e k := by omega
    change g.weight (e k) (r 0) < g.weight (e i) (r 0)
    rw [hr]
    exact h.2.2.1 lt

theorem choose_targets (h : FinalObstruction g) (hp : PinnedAnswer g 0 p) :
    ∃ r : Resources, r 0 = 0 ∧ BestPinnedAnswer g 0 (r 1) (r 2) p := by
  have hn := h.general.targets_ne (s := p) (i := 0) (j := 1) (k := 2)
    (by rw [hp.1]; decide) (by rw [hp.1]; decide) (by decide)
  obtain ⟨i, j, hj, hm⟩ := g.noNash_iff_strict_deviations.mp h.ordered.1 p
  have hz : i = 0 := by
    by_contra hi
    exact not_le_of_gt hm (hp.2 i hi j hj)
  subst i
  rw [hp.1] at hj
  have hwin : Improves g p 1 ∨ Improves g p 2 := by
    fin_cases j
    · exact (hj rfl).elim
    · exact .inl hm
    · exact .inr hm
  rcases lt_or_gt_of_ne hn with lt | lt
  · have win : Improves g p 2 := hwin.elim (fun a => lt_trans a lt) id
    exact ⟨Equiv.swap 1 2, by decide, by simpa [Equiv.swap_apply_def] using
      (show BestPinnedAnswer g 0 2 1 p from ⟨hp, win, lt.le⟩)⟩
  · have win : Improves g p 1 := hwin.elim id (fun a => lt_trans a lt)
    exact ⟨Equiv.refl _, rfl, hp, win, lt.le⟩

theorem best_rename (he : e 0 = 0) (hr : r 0 = 0) (hb : BestPinnedAnswer g 0 (r 1) (r 2) p) :
    BestPinnedAnswer (Rename.game e r g) 0 1 2 (Rename.profile e r p) := by
  refine ⟨(answer_rename he r 0).mpr (by rw [hr]; exact hb.1),
    (improves_rename he r 1).mpr hb.2.1, ?_⟩
  rw [deviation_rename, deviation_rename, he]
  exact hb.2.2

def triple : Profile := ![0,0,0,1,2]

structure Triple (g : Game 5 3) : Prop extends Frame g where
  order : g.weight 2 0 < g.weight 1 0
  best : BestPinnedAnswer g 0 1 2 triple

private theorem triple_sorted : ∀ a b c d : Resource,
    a ≤ b → b ≤ c → c ≤ d → TripleShape ![0,a,b,c,d] →
      ![0,a,b,c,d] = triple := by
  unfold TripleShape countAt triple
  decide +kernel

theorem triple_reduction (h : FinalObstruction g) (hp : PinnedAnswer g 0 p)
    (ht : TripleShape p) : ∃ game, Triple game := by
  obtain ⟨r, hr, hb⟩ := choose_targets h hp
  obtain ⟨e, he, sorted⟩ := sort_answers h.ordered p p hr
  let s := Rename.profile e r p
  have best : BestPinnedAnswer (Rename.game e r g) 0 1 2 s := best_rename he hr hb
  have hs : TripleShape s := by
    have count (j : Resource) (hj : j ≠ 0) : countAt p j = 1 := by
      fin_cases j
      · exact (hj rfl).elim
      · exact ht.2.1
      · exact ht.2.2
    exact ⟨(count_rename e r p 0).trans (by rw [hr]; exact ht.1),
      (count_rename e r p 1).trans (count _ (hr ▸ r.injective.ne (by decide : (1 : Resource) ≠ 0))),
      (count_rename e r p 2).trans (count _ (hr ▸ r.injective.ne (by decide : (2 : Resource) ≠ 0)))⟩
  have rep : ![0, s 1, s 2, s 3, s 4] = s := by
    funext i
    fin_cases i
    · exact best.1.1.symm
    all_goals rfl
  have heq : s = triple := rep.symm.trans (triple_sorted _ _ _ _
    (sorted.first 1 2 (by decide) (by decide)) (sorted.first 2 3 (by decide) (by decide))
    (sorted.first 3 4 (by decide) (by decide)) (by rw [rep]; exact hs))
  have tie : s 1 = s 2 := by rw [heq]; rfl
  exact ⟨_, frame_rename h he hr, sorted.last 1 2 (by decide) (by decide) tie tie, heq ▸ best⟩

end Ponds.FivePlayers.Final
