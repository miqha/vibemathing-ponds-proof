import FivePlayersMenus

/-!
The binary-menu reduction of experiments/tie1214/binary.md. Each group can
remember the history of the two external loads. We use maximality in a finite
set of outputs to prove termination without fixing a deterministic selector.
-/

namespace Ponds.Pairs

open Finset Menus

variable {n : ℕ}

structure Data (n : ℕ) where
  a : Fin n → ℝ
  b : Fin n → ℝ
  r : ℝ
  apos : ∀ i, 0 < a i
  bpos : ∀ i, 0 < b i
  rpos : 0 < r

namespace Data

variable (d : Data n)

noncomputable def X (S : Finset (Fin n)) := ∑ i ∈ S, d.a i
noncomputable def Y (S : Finset (Fin n)) := ∑ i ∈ S, d.b i
noncomputable def ratio (i : Fin n) := d.a i / d.b i

theorem X_nonneg (S) : 0 ≤ d.X S := sum_nonneg fun i _ => (d.apos i).le
theorem Y_nonneg (S) : 0 ≤ d.Y S := sum_nonneg fun i _ => (d.bpos i).le

theorem X_mono {S T} (h : S ⊆ T) : d.X S ≤ d.X T :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (d.apos i).le)

theorem Y_mono {S T} (h : S ⊆ T) : d.Y S ≤ d.Y T :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (d.bpos i).le)

/-- S is the subset choosing the second resource. Here r = reward B / reward A,
t = r * (background A + X G), and p = background B. -/
structure Stable (G : Finset (Fin n)) (t p : ℝ) (S : Finset (Fin n)) : Prop where
  sub : S ⊆ G
  first : ∀ i ∈ G, i ∉ S → t ≤ d.r * d.X S + d.ratio i * (p + d.Y S) + d.a i
  second : ∀ i ∈ S, d.r * d.X S + d.ratio i * (p + d.Y S) ≤ t + d.r * d.a i

/-- Admissible outputs need not be unique. Each one must be extendible to
some admissible output at every later input. -/
structure Rule (G : Finset (Fin n)) where
  good : ℝ → ℝ → Finset (Fin n) → Prop
  start : ∀ t p, d.r * d.X G ≤ t → 0 ≤ p → ∃ S, good t p S
  sound : ∀ {t p S}, good t p S → d.Stable G t p S
  step : ∀ {t p S u q}, good t p S → t ≤ u → q ≤ p → 0 ≤ q →
    ∃ T, good u q T ∧ d.X S ≤ d.X T ∧ d.Y S ≤ d.Y T

end Data

abbrev Output (n : ℕ) := Fin 3 → Finset (Fin n)

/-- Group j plays between j and j + 1. -/
noncomputable def columns (g : Game n 3) (j : Fin 3) : Data n where
  a i := g.weight i j
  b i := g.weight i (j + 1)
  r := g.reward (j + 1) / g.reward j
  apos i := g.weight_pos i j
  bpos i := g.weight_pos i (j + 1)
  rpos := div_pos (g.reward_pos _) (g.reward_pos _)

private theorem next_prev (j : Fin 3) : j + 1 + 2 = j := by fin_cases j <;> decide
private theorem prev_next (j : Fin 3) : j + 2 + 1 = j := by fin_cases j <;> decide

section FixedPoint

variable (d : Fin 3 → Data n) (G : Output n) (bg : Fin 3 → ℝ)

/-- The contributions of other groups at the first and second resources. -/
noncomputable def inputT (S : Output n) (j : Fin 3) :=
  (d j).r * (bg j + (d (j + 2)).Y (S (j + 2)) + (d j).X (G j))

noncomputable def inputP (S : Output n) (j : Fin 3) :=
  bg (j + 1) + ((d (j + 1)).X (G (j + 1)) - (d (j + 1)).X (S (j + 1)))

private theorem inputP_nonneg (hb : ∀ j, 0 ≤ bg j) {S : Output n}
    (hs : ∀ j, S j ⊆ G j) (j : Fin 3) : 0 ≤ inputP d G bg S j :=
  add_nonneg (hb _) (sub_nonneg.mpr ((d _).X_mono (hs _)))

private def reached (R : ∀ j, (d j).Rule (G j)) (S : Output n) : Prop :=
  ∀ j, ∃ t p, (R j).good t p (S j) ∧ t ≤ inputT d G bg S j ∧ inputP d G bg S j ≤ p

private noncomputable def score (S : Output n) : ℝ :=
  ∑ j, ((d j).X (S j) + (d j).Y (S j))

theorem fixed_point (hb : ∀ j, 0 ≤ bg j) (R : ∀ j, (d j).Rule (G j)) :
    ∃ S : Output n, ∀ j, (d j).Stable (G j) (inputT d G bg S j) (inputP d G bg S j) (S j) := by
  classical
  let empty : Output n := fun _ => ∅
  have monotone {S T : Output n} (hx : ∀ j, (d j).X (S j) ≤ (d j).X (T j))
      (hy : ∀ j, (d j).Y (S j) ≤ (d j).Y (T j)) (j : Fin 3) :
      inputT d G bg S j ≤ inputT d G bg T j ∧ inputP d G bg T j ≤ inputP d G bg S j :=
    ⟨mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left (hy _) _) _) (d j).rpos.le,
     add_le_add_left (sub_le_sub_left (hx _) _) _⟩
  let pool := univ.filter (reached d G bg R)
  have nonempty : pool.Nonempty := by
    choose S hs using fun j => (R j).start (inputT d G bg empty j) (inputP d G bg empty j)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (add_nonneg (hb j) ((d _).Y_nonneg _))) (d j).rpos.le)
      (inputP_nonneg d G bg hb (S := empty) (fun _ => empty_subset _) j)
    refine ⟨S, mem_filter.mpr ⟨mem_univ _, fun j => ⟨_, _, hs j, ?_⟩⟩⟩
    exact monotone (fun k => (d k).X_mono (empty_subset _))
      (fun k => (d k).Y_mono (empty_subset _)) j
  obtain ⟨S, hs, hmax⟩ := exists_max_image pool (score d) nonempty
  have previous := (mem_filter.mp hs).2
  have sub (j) : S j ⊆ G j := by
    obtain ⟨t, p, hg, _⟩ := previous j
    exact ((R j).sound hg).sub
  have update (j) : ∃ U, (R j).good (inputT d G bg S j) (inputP d G bg S j) U ∧
      (d j).X (S j) ≤ (d j).X U ∧ (d j).Y (S j) ≤ (d j).Y U := by
    obtain ⟨t, p, hg, ht, hp⟩ := previous j
    exact (R j).step hg ht hp (inputP_nonneg d G bg hb sub j)
  choose T hT hx hy using update
  have hmem : T ∈ pool :=
    mem_filter.mpr ⟨mem_univ _, fun j => ⟨_, _, hT j, monotone hx hy j⟩⟩
  have same (j) : (d j).X (S j) = (d j).X (T j) ∧ (d j).Y (S j) = (d j).Y (T j) := by
    have le := hmax T hmem
    by_contra hne
    apply not_lt_of_ge le
    apply sum_lt_sum (fun k _ => add_le_add (hx k) (hy k))
    refine ⟨j, mem_univ _, ?_⟩
    rcases (hx j).eq_or_lt with he | h
    · exact add_lt_add_of_le_of_lt he.le ((hy j).lt_of_ne (fun h => hne ⟨he, h⟩))
    · exact add_lt_add_of_lt_of_le h (hy j)
  refine ⟨T, fun j => ?_⟩
  have answer := (R j).sound (hT j)
  simpa only [inputT, inputP, (same (j + 2)).2, (same (j + 1)).1] using answer

end FixedPoint

def groups (f : Fin n → Fin 3) (j : Fin 3) := univ.filter fun i => f i = j

def profile (f : Fin n → Fin 3) (S : Output n) (i : Fin n) :=
  if i ∈ S (f i) then f i + 1 else f i

private theorem load_identity (g : Game n 3) (f : Fin n → Fin 3) (S : Output n)
    (hs : ∀ j, S j ⊆ groups f j) (j : Fin 3) :
    g.load (profile f S) j =
      (columns g j).X (groups f j) - (columns g j).X (S j) + (columns g (j + 2)).Y (S (j + 2)) := by
  have origin {i k} (h : i ∈ S k) : f i = k := (mem_filter.mp (hs k h)).2
  have residents : (univ.filter fun i => profile f S i = j) =
      (groups f j \ S j) ∪ S (j + 2) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff, groups, profile]
    constructor
    · split
      · rename_i h
        intro he
        right
        simpa [← he, next_prev] using h
      · rename_i h
        intro he
        exact Or.inl ⟨he, he ▸ h⟩
    · rintro (⟨he, h⟩ | h)
      · simp [he, h]
      · simp [origin h, h, prev_next]
  have disj : Disjoint (groups f j \ S j) (S (j + 2)) := by
    refine disjoint_left.mpr fun i hi h => ?_
    have he := (mem_filter.mp (mem_sdiff.mp hi).1).2
    have hne : j ≠ j + 2 := by fin_cases j <;> decide
    exact hne (he.symm.trans (origin h))
  rw [Game.load, residents, sum_union disj]
  simp only [columns, Data.X, Data.Y, prev_next]
  exact congrArg (· + ∑ i ∈ S (j + 2), g.weight i j)
    (eq_sub_of_add_eq (sum_sdiff (hs j)))

theorem equilibrium_of_fixed_point (g : Game n 3) (bg : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ bg j)
    (M : Menu n) (f : Fin n → Fin 3) (hm : ∀ i, M i = {f i, f i + 1}) (S : Output n)
    (hs : ∀ j, (columns g j).Stable (groups f j) (inputT (columns g) (groups f) bg S j)
      (inputP (columns g) (groups f) bg S j) (S j)) :
    g.RestrictedNash bg M (profile f S) := by
  have hl := load_identity g f S (fun j => (hs j).sub)
  have hfirst (j) : inputT (columns g) (groups f) bg S j =
      (columns g j).r * (columns g j).X (S j) +
        (columns g j).r * (bg j + g.load (profile f S) j) := by
    rw [hl, inputT]
    ring
  have hsecond (j) : inputP (columns g) (groups f) bg S j + (columns g j).Y (S j) =
      bg (j + 1) + g.load (profile f S) (j + 1) := by
    rw [hl, inputP, next_prev]
    ring
  apply (g.restrictedNash_iff_cross bg hb M _).mpr
  constructor
  · intro i
    rw [hm, profile]
    split <;> simp
  intro i k hk hne
  have hp := g.reward_pos (f i)
  have hw := g.weight_pos i (f i + 1)
  rw [hm, mem_insert, mem_singleton] at hk
  by_cases hi : i ∈ S (f i)
  · have he : profile f S i = f i + 1 := if_pos hi
    rw [he] at hne ⊢
    rw [hk.resolve_right hne]
    have stay := (hs (f i)).second i hi
    rw [hfirst, hsecond, add_assoc] at stay
    have cmp := le_of_add_le_add_left stay
    simp only [Data.ratio, columns] at cmp
    field_simp [hw, hp] at cmp
    linarith only [(div_le_div_iff₀ hw hp).mp cmp]
  · have he : profile f S i = f i := if_neg hi
    rw [he] at hne ⊢
    rw [hk.resolve_left hne]
    have stay := (hs (f i)).first i (by simp [groups]) hi
    rw [hfirst, hsecond, add_assoc] at stay
    have cmp := le_of_add_le_add_left stay
    simp only [Data.ratio, columns] at cmp
    field_simp [hw, hp] at cmp
    linarith only [(div_le_div_iff₀ hp hw).mp cmp]

def PairSelection (n : ℕ) : Prop :=
  ∀ (d : Data n) (G : Finset (Fin n)), Nonempty (d.Rule G)

theorem binary_of_selection (select : PairSelection n) {bg : Fin 3 → ℝ}
    (hb : ∀ j, 0 ≤ bg j) : BinaryBase n bg := by
  classical
  intro g M hm
  have orient : ∀ A : Finset (Fin 3), A.card = 2 → ∃ j, A = {j, j + 1} := by decide
  choose f hf using fun i => orient (M i) (hm i)
  let R (j) := Classical.choice (select (columns g j) (groups f j))
  obtain ⟨S, hs⟩ := fixed_point (columns g) (groups f) bg hb R
  exact ⟨_, equilibrium_of_fixed_point g bg hb M f hf S hs⟩

end Ponds.Pairs
