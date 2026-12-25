import FivePlayers

/-! The empty third resource argument from `experiments/five1221/empty.md`. -/

namespace Ponds.FivePlayers

open Finset
open scoped BigOperators

private def residents (s : Profile) (j : Fin 3) : Finset (Fin 5) :=
  univ.filter (fun i => s i = j)

private theorem mem_residents {s : Profile} {j : Fin 3} {i : Fin 5} :
    i ∈ residents s j ↔ s i = j := by simp [residents]

private theorem payoff_at (g : Game 5 3) {s : Profile} {j : Fin 3} {i : Fin 5}
    (hi : s i = j) :
    g.payoff s i = g.weight i j * (g.reward j / g.load s j) := by
  rw [Game.payoff, hi, mul_comm, mul_div_assoc]

private theorem payoff_le_reward (g : Game 5 3) (s : Profile) (i : Fin 5) :
    g.payoff s i ≤ g.reward (s i) := by
  apply (div_le_iff₀ (g.load_pos_of_choice s i)).mpr
  exact mul_le_mul_of_nonneg_left (g.weight_le_load_of_choice s i) (g.reward_pos _).le

private theorem sum_payoff (g : Game 5 3) {s : Profile} {j : Fin 3} {i : Fin 5}
    (hi : s i = j) :
    ∑ k ∈ residents s j, g.payoff s k = g.reward j := by
  calc
    _ = ∑ k ∈ residents s j, g.weight k j * (g.reward j / g.load s j) :=
      sum_congr rfl fun k hk => payoff_at g (mem_residents.mp hk)
    _ = g.load s j * (g.reward j / g.load s j) := by
      rw [← sum_mul]
      rfl
    _ = g.reward j := by
      have h := g.load_pos_of_choice s i
      rw [hi] at h
      rw [mul_comm, div_mul_cancel₀ _ h.ne']

private theorem load_with_entrant (g : Game 5 3) {s : Profile} {j : Fin 3} {i : Fin 5}
    (hi : s i ≠ j) :
    g.load s j + g.weight i j = ∑ k ∈ insert i (residents s j), g.weight k j := by
  rw [sum_insert (fun h => hi (mem_residents.mp h)), add_comm]
  rfl

private theorem resource_split (a b c j : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : j = a ∨ j = b ∨ j = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp_all

/-- With the distinguished player's weights on A and B scaled to one,
an improving switch from an answer with C empty makes every answer on B
a full equilibrium. -/
theorem nash_of_empty_third_normalized (g : Game 5 3) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmax : ∀ j, g.reward j ≤ g.reward a)
    (hwa : ∀ i, g.weight i a ≤ 1) (ha0 : g.weight 0 a = 1) (hb0 : g.weight 0 b = 1)
    {p q : Profile} (hp : PinnedAnswer g a p) (hq : PinnedAnswer g b q)
    (hc : ∀ i, p i ≠ c) (hm : Improves g p b) : g.IsNash q := by
  classical
  let U := g.payoff p 0
  let V := g.deviationPayoff p 0 b
  let v := g.payoff q 0
  let Y := g.load p b
  let X := g.load q a
  change U < V at hm
  have hp0 : g.payoff p 0 = g.reward a / g.load p a := by
    rw [Game.payoff, hp.1, ha0, mul_one]
  have hq0 : v = g.reward b / g.load q b := by
    dsimp [v]
    rw [Game.payoff, hq.1, hb0, mul_one]
  have hV : V = g.reward b / (Y + 1) := by
    dsimp [V, Y]
    rw [Game.deviationPayoff, hb0, mul_one]
  have hX : 0 ≤ X := g.load_nonneg q a
  have hY : 0 ≤ Y := g.load_nonneg p b
  have hUpos : 0 < U := div_pos (mul_pos (g.reward_pos _) (g.weight_pos _ _))
    (g.load_pos_of_choice p 0)
  have hvpos : 0 < v := div_pos (mul_pos (g.reward_pos _) (g.weight_pos _ _))
    (g.load_pos_of_choice q 0)
  have hpartner : ∃ i, i ≠ 0 ∧ p i = a := by
    by_contra hn
    have hs := pinned_nash_of_singleton_at_max g a p hp hmax fun i hi hia => hn ⟨i, hi, hia⟩
    exact (not_lt_of_ge (hs 0 b (by simpa only [hp.1] using hab.symm))) hm
  have hB : ∃ i, p i = b := by
    obtain ⟨i, hi, hia⟩ := hpartner
    apply improving_target_occupied_of_partner g a b p hp hab.symm
    · exact ⟨i, hi, hia, by simpa only [ha0] using hwa i⟩
    · exact hm
  have hYpos : 0 < Y := by
    obtain ⟨i, hi⟩ := hB
    simpa only [hi] using g.load_pos_of_choice p i
  have hpA (i : Fin 5) (hi : p i = a) : g.payoff p i = g.weight i a * U := by
    rw [payoff_at g hi, show U = g.payoff p 0 from rfl, hp0]
  have hqB (i : Fin 5) (hi : q i = b) : g.payoff q i = g.weight i b * v := by
    rw [payoff_at g hi, hq0]
  have hpayP (i : Fin 5) (hi : i ≠ 0) : g.reward c ≤ g.payoff p i := by
    simpa only [g.deviationPayoff_of_empty p i c hc] using hp.2 i hi c (Ne.symm (hc i))
  have hT : g.reward c ≤ U := by
    obtain ⟨i, hi, hia⟩ := hpartner
    calc
      _ ≤ g.payoff p i := hpayP i hi
      _ = g.weight i a * U := hpA i hia
      _ ≤ U := by simpa using mul_le_mul_of_nonneg_right (hwa i) hUpos.le
  have hTpay (i : Fin 5) : g.reward c ≤ g.payoff p i := by
    by_cases hi : i = 0
    · simpa only [hi] using hT
    · exact hpayP i hi
  have hcompare (i : Fin 5) (hi : i ≠ 0) (hia : p i = a) :
      g.weight i b < g.weight i a := by
    have hs := hp.2 i hi b (by simpa only [hia] using hab.symm)
    rw [hpA i hia] at hs
    have hbpos := g.weight_pos i b
    change g.reward b * g.weight i b / (Y + g.weight i b) ≤ g.weight i a * U at hs
    have hVpos : 0 < V := hUpos.trans hm
    have hS : g.reward b = V * (Y + 1) :=
      (div_eq_iff (by linarith : Y + 1 ≠ 0)).mp hV.symm
    have hstrict : g.weight i b * (Y + 1) < g.weight i a * (Y + g.weight i b) := by
      have hmul := mul_lt_mul_of_pos_left hm (g.weight_pos i a)
      have hd := (div_lt_iff₀ (by linarith : 0 < Y + g.weight i b)).mp (hs.trans_lt hmul)
      rw [hS] at hd
      refine lt_of_mul_lt_mul_left ?_ hVpos.le
      calc
        V * (g.weight i b * (Y + 1)) = V * (Y + 1) * g.weight i b := by ring
        _ < g.weight i a * V * (Y + g.weight i b) := hd
        _ = V * (g.weight i a * (Y + g.weight i b)) := by ring
    apply lt_of_not_ge
    intro hk
    have h₁ := mul_le_mul_of_nonneg_right hk hY
    have h₂ := mul_le_mul_of_nonneg_right (hwa i) hbpos.le
    nlinarith
  have hreturn : g.deviationPayoff q 0 a ≤ v := by
    apply le_of_not_gt
    intro hn
    have hmove : v < g.reward a / (X + 1) := by
      rw [Game.deviationPayoff, ha0, mul_one] at hn
      exact hn
    have hstayOnB (i : Fin 5) (hi : i ≠ 0) (hib : q i = b) : p i = b := by
      rcases resource_split a b c (p i) hab hac hbc with hia | hib' | hic
      · have hb_lt := hcompare i hi hia
        have hpay := hq.2 i hi a (by simpa only [hib] using hab)
        rw [hqB i hib] at hpay
        change g.reward a * g.weight i a / (X + g.weight i a) ≤ g.weight i b * v at hpay
        have hdiv := div_le_div_of_nonneg_left (g.reward_pos a).le
          (by linarith [g.weight_pos i a] : 0 < X + g.weight i a)
          (by linarith [hwa i] : X + g.weight i a ≤ X + 1)
        have hcontra := calc
          g.weight i b * v < g.weight i a * v := mul_lt_mul_of_pos_right hb_lt hvpos
          _ < g.weight i a * (g.reward a / (X + 1)) :=
            mul_lt_mul_of_pos_left hmove (g.weight_pos i a)
          _ ≤ g.weight i a * (g.reward a / (X + g.weight i a)) :=
            mul_le_mul_of_nonneg_left hdiv (g.weight_pos i a).le
          _ = g.reward a * g.weight i a / (X + g.weight i a) := by ring
        exact (not_lt_of_ge hpay hcontra).elim
      · exact hib'
      · exact (hc i hic).elim
    have hloadB : g.load q b ≤ Y + 1 := by
      have hsub : residents q b ⊆ insert 0 (residents p b) := by
        intro i hi
        by_cases hi0 : i = 0
        · simp [hi0]
        · exact mem_insert_of_mem (mem_residents.mpr (hstayOnB i hi0 (mem_residents.mp hi)))
      have hs := sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => (g.weight_pos i b).le)
      rw [← load_with_entrant g (show p 0 ≠ b by rw [hp.1]; exact hab), hb0] at hs
      exact hs
    have hvV : V ≤ v := by
      rw [hV, hq0]
      exact div_le_div_of_nonneg_left (g.reward_pos b).le
        (by simpa only [hq.1] using g.load_pos_of_choice q 0) hloadB
    have hloadA : g.load p a ≤ X + 1 := by
      by_cases hal : ∀ i, i ≠ 0 → p i = a → q i = a
      · have hsub : residents p a ⊆ insert 0 (residents q a) := by
          intro i hi
          by_cases hi0 : i = 0
          · simp [hi0]
          · exact mem_insert_of_mem (mem_residents.mpr (hal i hi0 (mem_residents.mp hi)))
        have hs := sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => (g.weight_pos i a).le)
        rw [← load_with_entrant g (show q 0 ≠ a by rw [hq.1]; exact hab.symm), ha0] at hs
        exact hs
      · push_neg at hal
        obtain ⟨i, hi, hia, hiqa⟩ := hal
        have hiqc : q i = c := by
          rcases resource_split a b c (q i) hab hac hbc with he | he | he
          · exact (hiqa he).elim
          · exact (hab (hia.symm.trans (hstayOnB i hi he))).elim
          · exact he
        have hpay := payoff_le_reward g q i
        rw [hiqc] at hpay
        have hs := (hq.2 i hi a (by simpa only [hiqc] using hac)).trans hpay
        have hbound := hs.trans (hpayP i hi)
        rw [hpA i hia, show U = g.payoff p 0 from rfl, hp0] at hbound
        change g.reward a * g.weight i a / (X + g.weight i a) ≤ _ at hbound
        rw [mul_comm (g.reward a), mul_div_assoc] at hbound
        have hd := le_of_mul_le_mul_left hbound (g.weight_pos i a)
        have hden := (div_le_div_iff₀ (by linarith [g.weight_pos i a] : 0 < X + g.weight i a)
          (by simpa only [hp.1] using g.load_pos_of_choice p 0)).mp hd
        have := le_of_mul_le_mul_left hden (g.reward_pos a)
        linarith [hwa i]
    have hbound : g.reward a / (X + 1) ≤ U := by
      rw [show U = g.payoff p 0 from rfl, hp0]
      exact div_le_div_of_nonneg_left (g.reward_pos a).le
        (by simpa only [hp.1] using g.load_pos_of_choice p 0) hloadA
    exact (not_lt_of_ge hvV) ((hmove.trans_le hbound).trans hm)
  have hexit : g.deviationPayoff q 0 c ≤ v := by
    apply le_of_not_gt
    intro hn
    have hvT := hn.trans_le (g.deviationPayoff_le_reward q 0 c)
    let stay := residents p b ∩ residents q b
    let departed := residents p b \ residents q b
    let arrived := residents q b \ residents p b
    have hbig : Y + 1 < g.load q b := by
      have hpDen : 0 < Y + 1 := by linarith
      have hqDen : 0 < g.load q b := by simpa only [hq.1] using g.load_pos_of_choice q 0
      have h := (hvT.trans_le hT).trans hm
      rw [hV, hq0] at h
      exact lt_of_mul_lt_mul_left ((div_lt_div_iff₀ hqDen hpDen).mp h) (g.reward_pos b).le
    have hstay (i : Fin 5) (hi : i ∈ stay) : g.payoff q i ≤ g.payoff p i := by
      obtain ⟨hip, hiq⟩ := mem_inter.mp hi
      rw [payoff_at g (mem_residents.mp hip), payoff_at g (mem_residents.mp hiq)]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (g.reward_pos b).le hYpos (by linarith))
        (g.weight_pos i b).le
    have harr0 : 0 ∈ arrived := by
      exact mem_sdiff.mpr ⟨mem_residents.mpr hq.1, fun h => hab (hp.1.symm.trans (mem_residents.mp h))⟩
    have hnew (i : Fin 5) (hi : i ∈ arrived) : g.payoff q i < g.reward c := by
      by_cases hi0 : i = 0
      · simpa only [hi0] using hvT
      · obtain ⟨hiq, hip⟩ := mem_sdiff.mp hi
        have hia : p i = a := by
          rcases resource_split a b c (p i) hab hac hbc with he | he | he
          · exact he
          · exact (hip (mem_residents.mpr he)).elim
          · exact (hc i he).elim
        rw [hqB i (mem_residents.mp hiq)]
        have hh : g.weight i b ≤ 1 := (hcompare i hi0 hia).le.trans (hwa i)
        exact (by simpa using mul_le_mul_of_nonneg_right hh hvpos.le : g.weight i b * v ≤ v)
          |>.trans_lt hvT
    have hdSum : ∑ i ∈ departed, g.payoff p i ≥ (departed.card : ℝ) * g.reward c := by
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum (s := departed) fun i _ => hTpay i)
    have haSum : ∑ i ∈ arrived, g.payoff q i < (arrived.card : ℝ) * g.reward c := by
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_lt_sum (s := arrived) (fun i hi => (hnew i hi).le) ⟨0, harr0, hnew 0 harr0⟩)
    have hsumQ := sum_payoff g hq.1
    obtain ⟨iB, hiB⟩ := hB
    have hsumP := sum_payoff g hiB
    have hdp : departed ∪ stay = residents p b := by
      ext i
      simp only [departed, stay, mem_union, mem_sdiff, mem_inter]
      tauto
    have haQ : arrived ∪ stay = residents q b := by
      ext i
      simp only [arrived, stay, mem_union, mem_sdiff, mem_inter]
      tauto
    have hds : Disjoint departed stay := by
      rw [disjoint_left]
      exact fun _ hd hs => (mem_sdiff.mp hd).2 (mem_inter.mp hs).2
    have has : Disjoint arrived stay := by
      rw [disjoint_left]
      exact fun _ hd hs => (mem_sdiff.mp hd).2 (mem_inter.mp hs).1
    rw [← hdp, sum_union hds] at hsumP
    rw [← haQ, sum_union has] at hsumQ
    have hs := sum_le_sum (s := stay) hstay
    have hcard : departed.card < arrived.card := by
      have hmul : (departed.card : ℝ) * g.reward c < (arrived.card : ℝ) * g.reward c := by
        linarith
      exact_mod_cast lt_of_mul_lt_mul_right hmul (g.reward_pos c).le
    have hcardB : (residents p b).card < (residents q b).card := by
      rw [← hdp, ← haQ, card_union_of_disjoint hds, card_union_of_disjoint has]
      exact Nat.add_lt_add_right hcard _
    have hnewi : ∃ i, i ≠ 0 ∧ i ∈ arrived := by
      apply Classical.byContradiction
      intro hnone
      have hsub : residents q b ⊆ insert 0 (residents p b) := by
        intro i hi
        by_cases h0 : i = 0
        · simp [h0]
        · by_cases hp : i ∈ residents p b
          · exact mem_insert_of_mem hp
          · exact (hnone ⟨i, h0, mem_sdiff.mpr ⟨hi, hp⟩⟩).elim
      have h := sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => (g.weight_pos i b).le)
      rw [← load_with_entrant g (show p 0 ≠ b by rw [hp.1]; exact hab), hb0] at h
      exact (not_le_of_gt hbig) h
    obtain ⟨i, hi, hin⟩ := hnewi
    have hib := mem_residents.mp (mem_sdiff.mp hin).1
    have hia : p i = a := by
      rcases resource_split a b c (p i) hab hac hbc with he | he | he
      · exact he
      · exact ((mem_sdiff.mp hin).2 (mem_residents.mpr he)).elim
      · exact (hc i he).elim
    have disjointAB (s : Profile) : Disjoint (residents s a) (residents s b) := by
      rw [disjoint_left]
      exact fun _ h₁ h₂ => hab ((mem_residents.mp h₁).symm.trans (mem_residents.mp h₂))
    have hpAll : residents p a ∪ residents p b = univ := by
      ext k
      rcases resource_split a b c (p k) hab hac hbc with he | he | he
      · simp [mem_residents, he]
      · simp [mem_residents, he]
      · exact (hc k he).elim
    have hPA : (residents p a).card + (residents p b).card = 5 := by
      rw [← card_union_of_disjoint (disjointAB p), hpAll, card_univ, Fintype.card_fin]
    have hQA : (residents q a).card + (residents q b).card ≤ 5 := by
      simpa only [card_union_of_disjoint (disjointAB q), Fintype.card_fin] using
        card_le_univ (s := residents q a ∪ residents q b)
    have hcardA : (residents q a).card + 1 ≤ (residents p a).card := by omega
    have hloadBound : X + g.weight i a ≤ ((residents p a).card : ℝ) := by
      rw [load_with_entrant g (show q i ≠ a by rw [hib]; exact hab.symm)]
      calc
        _ ≤ ∑ _ ∈ insert i (residents q a), (1 : ℝ) := sum_le_sum fun k _ => hwa k
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, mul_one, card_insert_of_not_mem
            (fun h => hab ((mem_residents.mp h).symm.trans hib))]
          exact_mod_cast hcardA
    have hbudget : ((residents p a).card : ℝ) * g.reward c ≤ g.reward a := by
      rw [← sum_payoff g hp.1]
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := residents p a) (fun k _ => hTpay k)
    have hdev : g.weight i a * g.reward c ≤ g.deviationPayoff q i a := by
      have h := (mul_le_mul_of_nonneg_right hloadBound (g.reward_pos c).le).trans hbudget
      have hd : 0 < X + g.weight i a := by linarith [g.weight_pos i a]
      rw [Game.deviationPayoff, mul_comm (g.reward a), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mpr (by linarith)) (g.weight_pos i a).le
    have hpay : g.payoff q i < g.weight i a * g.reward c := by
      rw [hqB i hib]
      exact (mul_lt_mul_of_pos_right (hcompare i hi hia) hvpos).trans
        (mul_lt_mul_of_pos_left hvT (g.weight_pos i a))
    exact (not_lt_of_ge (hq.2 i hi a (by simpa only [hib] using hab))) (hpay.trans_le hdev)
  intro i j hj
  by_cases hi : i = 0
  · subst i
    rcases resource_split a b c j hab hac hbc with rfl | rfl | rfl
    · exact hreturn
    · exact (hj hq.1.symm).elim
    · exact hexit
  · exact hq.2 i hi j hj

private noncomputable def scaleColumns (g : Game 5 3) : Game 5 3 where
  reward := g.reward
  weight i j := g.weight i j / g.weight 0 j
  reward_pos := g.reward_pos
  weight_pos i j := div_pos (g.weight_pos i j) (g.weight_pos 0 j)

private theorem scale_payoff (g : Game 5 3) (s : Profile) (i : Fin 5) :
    (scaleColumns g).payoff s i = g.payoff s i := by
  have hl (j : Fin 3) : (scaleColumns g).load s j = g.load s j / g.weight 0 j := by
    simp only [Game.load, scaleColumns, div_eq_mul_inv, sum_mul]
  rw [Game.payoff, hl, Game.payoff]
  change g.reward (s i) * (g.weight i (s i) / g.weight 0 (s i)) /
    (g.load s (s i) / g.weight 0 (s i)) = _
  rw [← mul_div_assoc, div_div_div_cancel_right₀ (g.weight_pos 0 (s i)).ne']

private theorem scale_deviation (g : Game 5 3) (s : Profile) (i : Fin 5) (j : Fin 3)
    (hj : j ≠ s i) :
    (scaleColumns g).deviationPayoff s i j = g.deviationPayoff s i j := by
  rw [← Game.payoff_update _ _ _ _ hj, scale_payoff, g.payoff_update s i j hj]

/-- In the original units of the game, any stable response on B gives a
full equilibrium after a profitable switch from A with C empty. -/
theorem nash_of_empty_third (g : Game 5 3) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmax : ∀ j, g.reward j ≤ g.reward a)
    (hweight : ∀ i, g.weight i a ≤ g.weight 0 a)
    {p q : Profile} (hp : PinnedAnswer g a p) (hq : PinnedAnswer g b q)
    (hc : ∀ i, p i ≠ c) (hm : Improves g p b) : g.IsNash q := by
  have hpinned {j : Fin 3} {s : Profile} (hs : PinnedAnswer g j s) :
      PinnedAnswer (scaleColumns g) j s := by
    refine ⟨hs.1, fun i hi k hk => ?_⟩
    rw [scale_deviation g s i k hk, scale_payoff]
    exact hs.2 i hi k hk
  have hone (j : Fin 3) : (scaleColumns g).weight 0 j = 1 :=
    div_self (g.weight_pos 0 j).ne'
  have hbound (i : Fin 5) : (scaleColumns g).weight i a ≤ 1 :=
    (div_le_one (g.weight_pos 0 a)).mpr (hweight i)
  have hmove : Improves (scaleColumns g) p b := by
    rw [Improves, scale_payoff, scale_deviation g p 0 b (by rw [hp.1]; exact hab.symm)]
    exact hm
  have hn := nash_of_empty_third_normalized (scaleColumns g) a b c hab hac hbc
    hmax hbound (hone a) (hone b) (hpinned hp) (hpinned hq) hc hmove
  intro i j hj
  simpa only [scale_deviation g q i j hj, scale_payoff] using hn i j hj

/-- Under the pinning guarantee, a counterexample has no empty resource
in any response to the heaviest player on a highest-reward resource. -/
theorem pinned_occupied_at_max (g : Game 5 3) (a : Fin 3)
    (hmax : ∀ j, g.reward j ≤ g.reward a)
    (hweight : ∀ i, g.weight i a ≤ g.weight 0 a)
    (responses : ∀ j, ∃ q, PinnedAnswer g j q) (hno : ¬g.HasNash)
    {p : Profile} (hp : PinnedAnswer g a p) : ∀ j, ∃ i, p i = j := by
  obtain ⟨i, k, hk, hg⟩ := g.noNash_iff_strict_deviations.mp hno p
  have hi : i = 0 := by
    by_contra hne
    exact (not_lt_of_ge (hp.2 i hne k hk)) hg
  subst i
  have hka : k ≠ a := by simpa only [hp.1] using hk
  obtain ⟨q, hq⟩ := responses k
  have htarget : ∃ t, p t = k := by
    apply improving_target_occupied_of_partner g a k p hp hka _ hg
    apply Classical.byContradiction
    intro h
    exact hno ⟨p, pinned_nash_of_singleton_at_max g a p hp hmax
      (fun t ht htA => h ⟨t, ht, htA, hweight t⟩)⟩
  intro j
  by_cases hja : j = a
  · exact ⟨0, hp.1.trans hja.symm⟩
  by_cases hjk : j = k
  · rwa [hjk]
  apply Classical.byContradiction
  intro hempty
  exact hno ⟨q, nash_of_empty_third g a k j hka.symm (Ne.symm hja) (Ne.symm hjk) hmax hweight
    hp hq (fun t ht => hempty ⟨t, ht⟩) hg⟩

end Ponds.FivePlayers
