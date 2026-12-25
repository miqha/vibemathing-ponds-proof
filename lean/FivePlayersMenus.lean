import FivePlayersPosition

/-!
Induction on the number of complete menus, shared by the four-player and
five-player reductions. All witnesses are obtained for the same perturbed game.
-/

namespace Ponds.Menus

open Finset

abbrev Menu (n : ℕ) := Fin n → Finset (Fin 3)

variable {n : ℕ}

def full (M : Menu n) : Finset (Fin n) := univ.filter fun i => M i = univ

@[simp] theorem mem_full {M : Menu n} {i} : i ∈ full M ↔ M i = univ := by
  simp [full]

def cut (M : Menu n) (h : Fin n) (a : Fin 3) : Menu n :=
  Function.update M h ((M h).erase a)

theorem mem_cut {M : Menu n} {h i : Fin n} {a j : Fin 3} :
    j ∈ cut M h a i ↔ j ∈ M i ∧ (i = h → j ≠ a) := by
  by_cases hi : i = h
  · subst i
    simp [cut, and_comm]
  · simp [cut, Function.update_of_ne hi, hi]

theorem cut_full (M : Menu n) (h a) : full (cut M h a) = (full M).erase h := by
  ext i
  by_cases hi : i = h
  · subst i
    have hne : (M h).erase a ≠ univ :=
      fun he => not_mem_erase a (M h) (he.symm ▸ mem_univ a)
    simp [cut, hne]
  · simp [cut, Function.update_of_ne hi, hi]

theorem cut_nonempty {M : Menu n} (hm : ∀ i, (M i).Nonempty)
    {h} (hh : h ∈ full M) (a : Fin 3) (i) : (cut M h a i).Nonempty := by
  by_cases hi : i = h
  · subst i
    rw [cut, Function.update_self, mem_full.mp hh, ← card_pos, card_erase_of_mem (mem_univ a)]
    decide
  · simpa [cut, Function.update_of_ne hi] using hm i

/-- All surviving deviations are strictly worse. At least one restored action
is strictly better. The two comparisons refer to this same profile. -/
structure Witness (g : Game n 3) (bg : Fin 3 → ℝ) (M small : Menu n)
    (s : Fin n → Fin 3) : Prop where
  allowed : ∀ i, s i ∈ small i
  stay : ∀ i j, j ∈ small i → j ≠ s i →
    g.backgroundDeviationPayoff bg s i j < g.backgroundPayoff bg s i
  improve : ∃ i j, j ∈ M i ∧ j ∉ small i ∧
    g.backgroundPayoff bg s i < g.backgroundDeviationPayoff bg s i j

theorem witness_of_exists {g : Game n 3} {bg : Fin 3 → ℝ} {M small : Menu n}
    (gp : g.GeneralPosition bg) (hn : ¬ g.HasRestrictedNash bg M)
    (hsub : ∀ i, small i ⊆ M i) (hs : g.HasRestrictedNash bg small) :
    ∃ s, Witness g bg M small s := by
  obtain ⟨s, hs⟩ := hs
  exact ⟨s, hs.1, gp.strict_stay hs, g.exists_improving_restored_action bg small M hsub s hs hn⟩

def Pins (g : Game n 3) (bg : Fin 3 → ℝ) (M : Menu n) : Prop :=
  ∀ h a, a ∈ M h → ∃ s, Witness g bg M (Function.update M h {a}) s

def OneCut (g : Game n 3) (bg : Fin 3 → ℝ) (M : Menu n) : Prop :=
  ∀ h ∈ full M, ∀ a, ∃ s, Witness g bg M (cut M h a) s

def TwoCuts (g : Game n 3) (bg : Fin 3 → ℝ) (M : Menu n) : Prop :=
  ∀ h ∈ full M, ∀ k ∈ full M, h ≠ k → ∀ a b, ∃ s, Witness g bg M (cut (cut M h a) k b) s

/-- Existence for pinning any one player, with arbitrary nonempty menus on the rest. -/
def PinBase (n : ℕ) (bg : Fin 3 → ℝ) : Prop :=
  ∀ (g : Game n 3) (M : Menu n) (h : Fin n) (a : Fin 3), (∀ i, i ≠ h → (M i).Nonempty) →
    g.HasRestrictedNash bg (Function.update M h {a})

def BinaryBase (n : ℕ) (bg : Fin 3 → ℝ) : Prop :=
  ∀ (g : Game n 3) (M : Menu n), (∀ i, (M i).card = 2) → g.HasRestrictedNash bg M

def UpTo (n : ℕ) (bg : Fin 3 → ℝ) (limit : ℕ) : Prop :=
  ∀ (g : Game n 3) (M : Menu n), (∀ i, (M i).Nonempty) → (full M).card ≤ limit →
    g.HasRestrictedNash bg M

theorem pins_of_base {g : Game n 3} {bg : Fin 3 → ℝ} {M : Menu n}
    (gp : g.GeneralPosition bg) (hn : ¬ g.HasRestrictedNash bg M)
    (hm : ∀ i, (M i).Nonempty) (base : PinBase n bg) : Pins g bg M := by
  intro h a ha
  apply witness_of_exists gp hn _ (base g M h a (fun i _ => hm i))
  intro i
  by_cases hi : i = h
  · subst i
    simpa only [Function.update_self, singleton_subset_iff] using ha
  · simp [Function.update_of_ne hi]

theorem twoCuts_of_smaller {g : Game n 3} {bg : Fin 3 → ℝ} {M : Menu n}
    (gp : g.GeneralPosition bg) (hn : ¬ g.HasRestrictedNash bg M)
    (hm : ∀ i, (M i).Nonempty)
    (sub : ∀ N : Menu n, (∀ i, (N i).Nonempty) → (full N).card = (full M).card - 2 →
      g.HasRestrictedNash bg N) : TwoCuts g bg M := by
  intro h hh k hk hne a b
  have hk' : k ∈ full (cut M h a) := by
    rw [cut_full]
    exact mem_erase.mpr ⟨hne.symm, hk⟩
  apply witness_of_exists gp hn (fun i _ hj => (mem_cut.mp (mem_cut.mp hj).1).1)
  apply sub _ (cut_nonempty (cut_nonempty hm hh a) hk' b)
  rw [cut_full, card_erase_of_mem hk', cut_full, card_erase_of_mem hh]
  omega

theorem Witness.pin {g : Game n 3} {bg : Fin 3 → ℝ} {M : Menu n} {h a s}
    (w : Witness g bg M (Function.update M h {a}) s) :
    s h = a ∧ (∀ i, i ≠ h → ∀ j, j ∈ M i → j ≠ s i →
      g.backgroundDeviationPayoff bg s i j < g.backgroundPayoff bg s i) ∧
    ∃ j ∈ M h, j ≠ a ∧ g.backgroundPayoff bg s h < g.backgroundDeviationPayoff bg s h j := by
  refine ⟨by simpa using w.allowed h, fun i hi j hj => w.stay i j
    (by simpa [Function.update_of_ne hi] using hj), ?_⟩
  obtain ⟨i, j, hj, hout, hgain⟩ := w.improve
  by_cases hi : i = h
  · subst i
    exact ⟨j, hj, by simpa using hout, hgain⟩
  · exact (hout (by simpa [Function.update_of_ne hi] using hj)).elim

theorem Witness.one {g : Game n 3} {bg : Fin 3 → ℝ} {M : Menu n} {h a s}
    (w : Witness g bg M (cut M h a) s) :
    s h ≠ a ∧ g.backgroundPayoff bg s h < g.backgroundDeviationPayoff bg s h a := by
  obtain ⟨i, j, hj, hout, hgain⟩ := w.improve
  have he : ¬ (i = h → j ≠ a) := fun h => hout (mem_cut.mpr ⟨hj, h⟩)
  push_neg at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨(mem_cut.mp (w.allowed i)).2 rfl, hgain⟩

theorem Witness.two {g : Game n 3} {bg : Fin 3 → ℝ} {M : Menu n} {h k a b s}
    (w : Witness g bg M (cut (cut M h a) k b) s) :
    s h ≠ a ∧ s k ≠ b ∧
      (g.backgroundPayoff bg s h < g.backgroundDeviationPayoff bg s h a ∨
       g.backgroundPayoff bg s k < g.backgroundDeviationPayoff bg s k b) := by
  refine ⟨(mem_cut.mp (mem_cut.mp (w.allowed h)).1).2 rfl, (mem_cut.mp (w.allowed k)).2 rfl, ?_⟩
  obtain ⟨i, j, hj, hout, hgain⟩ := w.improve
  by_cases h₁ : i = h ∧ j = a
  · obtain ⟨rfl, rfl⟩ := h₁
    exact Or.inl hgain
  · have h₂ : ¬ (i = k → j ≠ b) :=
      fun hk => hout (mem_cut.mpr ⟨mem_cut.mpr ⟨hj, fun hi he => h₁ ⟨hi, he⟩⟩, hk⟩)
    push_neg at h₂
    obtain ⟨rfl, rfl⟩ := h₂
    exact Or.inr hgain

/-- The non-binary configurations used as inputs to the menu certificates. -/
structure Obstruction (g : Game n 3) (bg : Fin 3 → ℝ) (M : Menu n) : Prop where
  choices : ∀ i, 2 ≤ (M i).card
  someFull : (full M).Nonempty
  general : g.GeneralPosition bg
  failure : ¬ g.HasRestrictedNash bg M
  pin : Pins g bg M
  one : OneCut g bg M
  two : TwoCuts g bg M

def Exclusions (n : ℕ) (bg : Fin 3 → ℝ) (limit : ℕ) : Prop :=
  ∀ (g : Game n 3) (M : Menu n), (full M).card ≤ limit → Obstruction g bg M → False

/-- The induction hypothesis covers every game with fewer full menus, so it
also applies after the perturbation used at this step. -/
theorem by_full_count {bg : Fin 3 → ℝ} (hb : ∀ j, 0 ≤ bg j) {limit : ℕ}
    (pin : PinBase n bg) (binary : BinaryBase n bg) (ex : Exclusions n bg limit) :
    UpTo n bg limit := by
  suffices all : ∀ t, t ≤ limit → UpTo n bg t from all limit le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro hlim g M hm hc
    by_contra hn
    have choices (i : Fin n) : 2 ≤ (M i).card := by
      have hp := card_pos.mpr (hm i)
      by_contra! h
      obtain ⟨a, ha⟩ := card_eq_one.mp (show (M i).card = 1 by omega)
      have hs := pin g M i a (fun k _ => hm k)
      rw [← ha, Function.update_eq_self] at hs
      exact hn hs
    have someFull : (full M).Nonempty := by
      by_contra he
      apply hn
      apply binary
      intro i
      have hne : M i ≠ univ := fun h => he ⟨i, mem_full.mpr h⟩
      have hlt : (M i).card < (univ : Finset (Fin 3)).card :=
        card_lt_card (ssubset_univ_iff.mpr hne)
      simp at hlt
      exact le_antisymm (by omega) (choices i)
    obtain ⟨game, hno, gp⟩ := g.exists_general_failure bg hb M hn
    have hpos := card_pos.mpr someFull
    have smaller (N : Menu n) (hne : ∀ i, (N i).Nonempty)
        (hlt : (full N).card < (full M).card) : game.HasRestrictedNash bg N :=
      ih (full N).card (by omega) (by omega) game N hne le_rfl
    apply ex game M (hc.trans hlim)
    refine ⟨choices, someFull, gp, hno, pins_of_base gp hno hm pin, ?_,
      twoCuts_of_smaller gp hno hm (fun N hne hcard => smaller N hne (by omega))⟩
    intro h hh a
    apply witness_of_exists gp hno (fun i _ hj => (mem_cut.mp hj).1)
    apply smaller _ (cut_nonempty hm hh a)
    rw [cut_full]
    exact card_erase_lt_of_mem hh

end Ponds.Menus
