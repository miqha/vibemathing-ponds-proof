import FivePlayersMenus
import Mathlib.Data.Prod.Lex

/-!
Player and resource renamings for the tables in negative1215/four.md and
negative1215/five.md. A permutation maps new labels back to the old ones.
-/

namespace Ponds.Menus

open Finset

variable {n : ℕ}

namespace Rename

variable (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin 3))

def game (g : Game n 3) : Game n 3 where
  reward j := g.reward (q j)
  weight i j := g.weight (p i) (q j)
  reward_pos j := g.reward_pos (q j)
  weight_pos i j := g.weight_pos (p i) (q j)

def menu (M : Menu n) : Menu n := fun i => (M (p i)).map q.symm.toEmbedding

def profile (s : Fin n → Fin 3) : Fin n → Fin 3 := fun i => q.symm (s (p i))

@[simp] theorem mem_menu {M : Menu n} {i j} :
    j ∈ menu p q M i ↔ q j ∈ M (p i) := by
  simp only [menu, mem_map_equiv, Equiv.symm_symm]

@[simp] theorem mem_full_menu {M : Menu n} {i} :
    i ∈ full (menu p q M) ↔ p i ∈ full M := by
  rw [mem_full, mem_full, eq_univ_iff_forall, eq_univ_iff_forall]
  simp only [mem_menu]
  exact q.surjective.forall.symm

theorem full_card (M : Menu n) : (full (menu p q M)).card = (full M).card := by
  have he : (full (menu p q M)).map p.toEmbedding = full M := by
    ext i
    simp only [mem_map_equiv, mem_full_menu, Equiv.apply_symm_apply]
  rw [← he, card_map]

theorem menu_pin (M : Menu n) (h a) :
    menu p q (Function.update M (p h) {q a}) = Function.update (menu p q M) h {a} := by
  funext i
  by_cases hi : i = h
  · subst i
    rw [Function.update_self]
    ext j
    rw [mem_menu, Function.update_self, mem_singleton, mem_singleton, q.injective.eq_iff]
  · simp only [menu, Function.update_of_ne hi, Function.update_of_ne (p.injective.ne hi)]

theorem menu_cut (M : Menu n) (h a) :
    menu p q (cut M (p h) (q a)) = cut (menu p q M) h a := by
  funext i
  ext j
  simp only [mem_menu, mem_cut, p.injective.eq_iff, ne_eq, q.injective.eq_iff]

variable (g : Game n 3) (bg : Fin 3 → ℝ)

theorem mass (j) (S : Finset (Fin n)) :
    (game p q g).mass j S = g.mass (q j) (S.map p.toEmbedding) := by
  simp [Game.mass, sum_map, game]

theorem load (s : Fin n → Fin 3) (j) :
    (game p q g).load (profile p q s) j = g.load s (q j) := by
  unfold Game.load
  refine sum_equiv p ?_ (fun _ _ => rfl)
  intro i
  simp [profile, Equiv.symm_apply_eq]

theorem payoff (s : Fin n → Fin 3) (i) :
    (game p q g).backgroundPayoff (bg ∘ q) (profile p q s) i =
      g.backgroundPayoff bg s (p i) := by
  rw [Game.backgroundPayoff, load]
  simp [Game.backgroundPayoff, profile, game]

theorem deviation (s : Fin n → Fin 3) (i j) :
    (game p q g).backgroundDeviationPayoff (bg ∘ q) (profile p q s) i j =
      g.backgroundDeviationPayoff bg s (p i) (q j) := by
  rw [Game.backgroundDeviationPayoff, load]
  rfl

theorem profile_surjective : Function.Surjective (profile p q) := by
  intro t
  exact ⟨profile p.symm q.symm t, by funext i; simp [profile]⟩

theorem general (hp : g.GeneralPosition bg) : (game p q g).GeneralPosition (bg ∘ q) := by
  refine ⟨hp.rewards.comp q.injective, fun _ _ h => hp.halves _ _ (q.injective.ne h),
    ?_, ?_, ?_⟩
  · intro j S T he
    rw [mass, mass] at he
    exact map_injective p.toEmbedding (hp.sums _ he)
  · intro i j k S T hj hs ht hS hT
    rw [mass, mass]
    apply hp.ratios (p i) (q j) (q k) _ _ (q.injective.ne hj)
    · simpa only [mem_map_equiv, Equiv.symm_apply_apply] using hs
    · simpa only [mem_map_equiv, Equiv.symm_apply_apply] using ht
    · exact map_nonempty.mpr hS
    · exact map_nonempty.mpr hT
  · intro t i j hne
    obtain ⟨s, rfl⟩ := profile_surjective p q t
    rw [payoff, deviation]
    exact hp.payoffs s _ _ (fun he => hne (by simp [profile, ← he]))

theorem failure {M : Menu n} (hn : ¬ g.HasRestrictedNash bg M) :
    ¬ (game p q g).HasRestrictedNash (bg ∘ q) (menu p q M) := by
  rintro ⟨t, hs⟩
  obtain ⟨s, rfl⟩ := profile_surjective p q t
  apply hn
  refine ⟨s, ?_, ?_⟩
  · intro k
    obtain ⟨i, rfl⟩ := p.surjective k
    simpa only [mem_menu, profile, Equiv.apply_symm_apply] using hs.1 i
  intro k a ha hne
  obtain ⟨i, rfl⟩ := p.surjective k
  obtain ⟨j, rfl⟩ := q.surjective a
  rw [← payoff p q g bg, ← deviation p q g bg]
  exact hs.2 i j ((mem_menu p q).mpr ha) (fun he => hne (by simp [he, profile]))

theorem witness {M N : Menu n} (hw : ∃ s, Witness g bg M N s) :
    ∃ t, Witness (game p q g) (bg ∘ q) (menu p q M) (menu p q N) t := by
  obtain ⟨s, hw⟩ := hw
  refine ⟨profile p q s, ?_, ?_, ?_⟩
  · intro i
    simpa only [mem_menu, profile, Equiv.apply_symm_apply] using hw.allowed (p i)
  · intro i j hj hne
    rw [deviation, payoff]
    exact hw.stay _ _ ((mem_menu p q).mp hj) (fun he => hne (by simp [profile, ← he]))
  obtain ⟨k, a, ha, hout, hgain⟩ := hw.improve
  obtain ⟨i, rfl⟩ := p.surjective k
  obtain ⟨j, rfl⟩ := q.surjective a
  exact ⟨i, j, (mem_menu p q).mpr ha, mt (mem_menu p q).mp hout,
    by rw [payoff, deviation]; exact hgain⟩

theorem obstruction {M : Menu n} (h : Obstruction g bg M) :
    Obstruction (game p q g) (bg ∘ q) (menu p q M) := by
  refine ⟨fun i => by simpa only [menu, card_map] using h.choices (p i),
    card_pos.mp (by rw [full_card]; exact card_pos.mpr h.someFull),
    general p q g bg h.general, failure p q g bg h.failure, ?_, ?_, ?_⟩
  · intro i j hj
    rw [← menu_pin]
    exact witness p q g bg (h.pin _ _ ((mem_menu p q).mp hj))
  · intro i hi j
    rw [← menu_cut]
    exact witness p q g bg (h.one _ ((mem_full_menu p q).mp hi) _)
  · intro i hi k hk hne a b
    rw [← menu_cut, ← menu_cut]
    exact witness p q g bg (h.two _ ((mem_full_menu p q).mp hi)
      _ ((mem_full_menu p q).mp hk) (p.injective.ne hne) _ _)

end Rename

end Ponds.Menus
