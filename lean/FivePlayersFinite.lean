import FivePlayersReduction
import PairPrivate
import MenuTemplates

/-! The two lists of outstanding menu certificates from easy5_1221/details.md. -/

namespace Ponds.Menus

variable {n : ℕ}

theorem private_case_excluded {g : Game n 3} {bg : Fin 3 → ℝ} (hb : ∀ j, 0 ≤ bg j)
    (h : Obstruction g bg (rows (privateCase n))) : False := by
  obtain ⟨i, _⟩ := h.someFull
  let k : Fin n := ⟨0, (Nat.zero_le i.val).trans_lt i.isLt⟩
  apply h.failure
  refine privateThird g bg hb _ k (Finset.card_pos.mp (lt_of_lt_of_le (by decide) (h.choices k)))
    {0, 1} (by decide) ?_
  intro a ha
  have hn : a.val ≠ 0 := fun he => ha (Fin.ext he)
  rw [rows, privateCase, if_neg hn]
  rfl

/-- Each certificate handles one concrete menu with the tie-breakers from
the source formula. All comparisons refer to a single game g. -/
def Excludes (bg : Fin 3 → ℝ) (c : Codes n) : Prop :=
  ∀ g : Game n 3, Ordered g c → Obstruction g bg (rows c) → False

theorem exclusions_of_cover {bg : Fin 3 → ℝ} (hb : ∀ j, 0 ≤ bg j)
    {limit : ℕ} {ts : List (Codes n)} (cover : Cover limit ts)
    (cases : ∀ q : Equiv.Perm (Fin 3), ∀ c ∈ ts, Excludes (bg ∘ q) c) :
    Exclusions n bg limit := by
  intro g M hl h
  obtain ⟨q, game, c, obs, he, hc, ha, ord⟩ := sort_obstruction h
  rcases cover c hc ha obs.someFull (he.trans_le hl) with rfl | mem
  · exact private_case_excluded (fun j => hb (q j)) obs
  · exact cases q c mem game ord obs

end Ponds.Menus

namespace Ponds.FivePlayers

open Menus

def FourCases : Prop :=
  ∀ bg : Fin 3 → ℝ, (∀ j, 0 < bg j) → ∀ c ∈ fourTemplates, Excludes bg c

def FiveCases : Prop := ∀ c ∈ fiveTemplates, Excludes 0 c

theorem four_of_six_cases (cases : FourCases) : FourWithBackgrounds := by
  apply four_of_menu_exclusions (fun bg hb => pairMenus 4 bg (fun j => (hb j).le))
  intro bg hb
  exact exclusions_of_cover (fun j => (hb j).le) four_cover
    (fun q => cases (bg ∘ q) (fun j => hb (q j)))

theorem restricted_five_of_eight_cases (four : FourWithBackgrounds) (cases : FiveCases) :
    UpTo 5 0 3 :=
  restricted_five_of_menu_exclusions four (pairMenus 5 0 (by simp))
    (exclusions_of_cover (by simp) five_cover (fun _ => cases))

theorem five_of_finite_exclusions (cases4 : FourCases) (cases5 : FiveCases)
    (finalCases : ∀ g, FinalObstruction g → False) : FivePlayersThreeResources := by
  have four := four_of_six_cases cases4
  have reduced := restricted_five_of_eight_cases four cases5
  by_contra hn
  obtain ⟨g, h⟩ := final_obstruction four reduced hn
  exact finalCases g h

end Ponds.FivePlayers
