import PairSelectionVerified

/-!
The private third choice in experiments/easy5_1221/details.md. The other
players have a common two-element menu. We query the same two-resource
selector three times, with the extra player on B, absent, and on A.
-/

namespace Ponds.Pairs.Private

open Finset Menus

variable {n : ℕ} (g : Game n 3) (bg : Fin 3 → ℝ) (h : Fin n) (j : Fin 3)

def others (h : Fin n) := univ.erase h

def assignment (S : Finset (Fin n)) (x : Fin 3) (i : Fin n) :=
  if i = h then x else if i ∈ S then j + 1 else j

noncomputable def rivals (S : Finset (Fin n)) (k : Fin 3) : ℝ :=
  if k = j then (columns g j).X (others h) - (columns g j).X S
  else if k = j + 1 then (columns g j).Y S else 0

noncomputable def offer (S : Finset (Fin n)) (k : Fin 3) : ℝ :=
  g.reward k * g.weight h k / (bg k + rivals g h j S k + g.weight h k)

private theorem next_ne (j : Fin 3) : j + 1 ≠ j := by fin_cases j <;> decide

theorem rivals_nonneg {S} (hs : S ⊆ others h) (k) : 0 ≤ rivals g h j S k := by
  unfold rivals
  split
  · exact sub_nonneg.mpr ((columns g j).X_mono hs)
  split
  · exact (columns g j).Y_nonneg _
  · exact le_rfl

theorem load_eq {S} (hs : S ⊆ others h) (x k) :
    g.load (assignment h j S x) k = rivals g h j S k + if x = k then g.weight h k else 0 := by
  have he : (∑ i ∈ (others h).filter (fun i => assignment h j S x i = k), g.weight i k) =
      rivals g h j S k := by
    by_cases hk : k = j
    · subst k
      have hf : (others h).filter (fun i => assignment h j S x i = j) = others h \ S := by
        ext i
        rw [mem_filter, mem_sdiff]
        exact and_congr_right fun hi => by
          have hne := ne_of_mem_erase hi
          by_cases hS : i ∈ S <;> simp [assignment, hne, hS, next_ne]
      rw [hf, rivals, if_pos rfl]
      exact eq_sub_of_add_eq (sum_sdiff hs)
    by_cases hk' : k = j + 1
    · subst k
      have hf : (others h).filter (fun i => assignment h j S x i = j + 1) = S := by
        ext i
        rw [mem_filter]
        constructor
        · rintro ⟨hi, ha⟩
          by_contra hn
          simp [assignment, ne_of_mem_erase hi, hn, (next_ne j).symm] at ha
        · exact fun hi => ⟨hs hi, by simp [assignment, ne_of_mem_erase (hs hi), hi]⟩
      rw [hf, rivals, if_neg (next_ne j), if_pos rfl]
      rfl
    have hf : (others h).filter (fun i => assignment h j S x i = k) = ∅ := by
      ext i
      refine iff_of_false ?_ (by simp)
      intro hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      by_cases hS : i ∈ S <;>
        simp [assignment, ne_of_mem_erase hi, hS, Ne.symm hk, Ne.symm hk'] at he
    simp [hf, rivals, hk, hk']
  rw [Game.load, sum_filter, ← sum_erase_add _ _ (mem_univ h), ← sum_filter]
  unfold others at he
  rw [he]
  simp [assignment]

private theorem offer_antitone (hb : ∀ a, 0 ≤ bg a) {S T} (hs : S ⊆ others h) (k)
    (hle : rivals g h j S k ≤ rivals g h j T k) :
    offer g bg h j T k ≤ offer g bg h j S k :=
  div_le_div_of_nonneg_left (mul_pos (g.reward_pos k) (g.weight_pos h k)).le
    (add_pos_of_nonneg_of_pos (add_nonneg (hb k) (rivals_nonneg g h j hs k)) (g.weight_pos h k))
    (add_le_add_right (add_le_add_left hle _) _)

def Answer (S : Finset (Fin n)) (x : Fin 3) : Prop :=
  (columns g j).Stable (others h)
    ((columns g j).r * (bg j + (columns g j).X (others h) +
      if x = j then g.weight h j else 0))
    (bg (j + 1) + if x = j + 1 then g.weight h (j + 1) else 0) S

theorem equilibrium (hb : ∀ a, 0 ≤ bg a) {M : Menu n}
    (hm : ∀ i, i ≠ h → M i = {j, j + 1}) {S x}
    (ans : Answer g bg h j S x) (hx : x ∈ M h)
    (best : ∀ k ∈ M h, offer g bg h j S k ≤ offer g bg h j S x) :
    g.RestrictedNash bg M (assignment h j S x) := by
  unfold Answer at ans
  have hl := load_eq g h j ans.sub x
  have ha : (columns g j).r * (bg j + (columns g j).X (others h) +
      if x = j then g.weight h j else 0) =
      (columns g j).r * (columns g j).X S +
      (columns g j).r * (bg j + g.load (assignment h j S x) j) := by
    rw [hl, rivals, if_pos rfl]
    ring
  have hb' : (bg (j + 1) + if x = j + 1 then g.weight h (j + 1) else 0) +
      (columns g j).Y S = bg (j + 1) + g.load (assignment h j S x) (j + 1) := by
    rw [hl, rivals, if_neg (next_ne j), if_pos rfl]
    ring
  apply (g.restrictedNash_iff_cross bg hb M _).mpr
  constructor
  · intro i
    by_cases hi : i = h
    · simpa [hi, assignment] using hx
    · rw [hm i hi]
      by_cases hin : i ∈ S <;> simp [assignment, hi, hin]
  intro i k hk hne
  by_cases hi : i = h
  · subst i
    have he : assignment h j S x h = x := by simp [assignment]
    rw [he] at hne ⊢
    have pos (l) := add_pos_of_nonneg_of_pos
      (add_nonneg (hb l) (rivals_nonneg g h j ans.sub l)) (g.weight_pos h l)
    have cmp := (div_le_div_iff₀ (pos k) (pos x)).mp (best k hk)
    rw [hl, hl, if_pos rfl, if_neg hne.symm, add_zero, ← add_assoc]
    exact cmp
  rw [hm i hi, mem_insert, mem_singleton] at hk
  have hp := g.reward_pos j
  have hw := g.weight_pos i (j + 1)
  by_cases hin : i ∈ S
  · have he : assignment h j S x i = j + 1 := by simp [assignment, hi, hin]
    rw [he] at hne ⊢
    rw [hk.resolve_right hne]
    have stay := ans.second i hin
    rw [ha, hb', add_assoc] at stay
    have cmp := le_of_add_le_add_left stay
    simp only [Data.ratio, columns] at cmp
    field_simp [hw, hp] at cmp
    linarith only [(div_le_div_iff₀ hw hp).mp cmp]
  · have he : assignment h j S x i = j := by simp [assignment, hi, hin]
    rw [he] at hne ⊢
    rw [hk.resolve_left hne]
    have stay := ans.first i (by simp [others, hi]) hin
    rw [ha, hb', add_assoc] at stay
    have cmp := le_of_add_le_add_left stay
    simp only [Data.ratio, columns] at cmp
    field_simp [hw, hp] at cmp
    linarith only [(div_le_div_iff₀ hp hw).mp cmp]

theorem exists_equilibrium (hb : ∀ a, 0 ≤ bg a) {M : Menu n}
    (hh : (M h).Nonempty) (hm : ∀ i, i ≠ h → M i = {j, j + 1}) :
    g.HasRestrictedNash bg M := by
  let d := columns g j
  let R := Classical.choice (pairSelection n d (others h))
  let v := bg j + d.X (others h)
  let t := d.r * v
  have ht : d.r * d.X (others h) ≤ t :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hb j)) d.rpos.le
  have hp := hb (j + 1)
  have hw := (g.weight_pos h (j + 1)).le
  obtain ⟨L, hl⟩ := R.start t (bg (j + 1) + g.weight h (j + 1)) ht (add_nonneg hp hw)
  obtain ⟨S, hs, xl, yl⟩ := R.step hl le_rfl (le_add_of_nonneg_right hw) hp
  have hu : t ≤ d.r * (v + g.weight h j) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (g.weight_pos h j).le) d.rpos.le
  obtain ⟨T, ht', xt, yt⟩ := R.step hs hu le_rfl hp
  obtain ⟨x, hx, best⟩ := exists_max_image (M h) (offer g bg h j S) hh
  -- Relative to the middle answer, the chosen offer can only improve.
  suffices ∃ U, Answer g bg h j U x ∧ rivals g h j U x ≤ rivals g h j S x ∧
      ∀ k, k ≠ x → rivals g h j S k ≤ rivals g h j U k by
    obtain ⟨U, ans, own, other⟩ := this
    refine ⟨_, equilibrium g bg h j hb hm ans hx ?_⟩
    intro k hk
    by_cases he : k = x
    · exact he ▸ le_rfl
    · exact (offer_antitone g bg h j hb (R.sound hs).sub k (other k he)).trans
        ((best k hk).trans (offer_antitone g bg h j hb ans.sub x own))
  by_cases ha : x = j
  · subst x
    refine ⟨T, ?_, ?_, ?_⟩
    · simpa only [Answer, if_pos rfl, if_neg (next_ne j).symm, add_zero] using R.sound ht'
    · simpa only [rivals, if_pos rfl] using sub_le_sub_left xt (d.X (others h))
    · intro k hk
      by_cases he : k = j + 1
      · simpa only [rivals, if_neg hk, if_pos he] using yt
      · simp [rivals, hk, he]
  by_cases hb' : x = j + 1
  · subst x
    refine ⟨L, ?_, ?_, ?_⟩
    · simpa only [Answer, if_pos rfl, if_neg (next_ne j), add_zero] using R.sound hl
    · simpa only [rivals, if_neg (next_ne j), if_pos rfl] using yl
    · intro k hk
      by_cases he : k = j
      · simpa only [rivals, if_pos he] using sub_le_sub_left xl (d.X (others h))
      · simp [rivals, hk, he]
  refine ⟨S, ?_, le_rfl, fun _ _ => le_rfl⟩
  simpa only [Answer, if_neg ha, if_neg hb', add_zero] using R.sound hs

end Ponds.Pairs.Private

namespace Ponds

/-- Every player except h has the same two choices. The distinguished player
may use any nonempty menu, including the full set of three resources. -/
theorem privateThird {n : ℕ} (g : Game n 3) (bg : Fin 3 → ℝ) (hb : ∀ a, 0 ≤ bg a)
    (M : Menus.Menu n) (h : Fin n) (hh : (M h).Nonempty)
    (A : Finset (Fin 3)) (ha : A.card = 2) (hm : ∀ i, i ≠ h → M i = A) :
    g.HasRestrictedNash bg M := by
  have orient : ∀ B : Finset (Fin 3), B.card = 2 → ∃ j, B = {j, j + 1} := by decide
  obtain ⟨j, rfl⟩ := orient A ha
  exact Pairs.Private.exists_equilibrium g bg h j hb hh hm

end Ponds
