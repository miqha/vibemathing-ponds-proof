import FourPlayersThreeCatalog
import Mathlib.Data.List.Sort

/-! The structural check that connects each group of initial clauses to one of
the four-player relaxation hypotheses. -/

namespace Ponds.FourPlayersThree

open Ponds.Certificates

def pos (a : ℕ) : Lit := ⟨a, true⟩

def neg (a : ℕ) : Lit := ⟨a, false⟩

def signedCode (l : Lit) : ℤ :=
  if l.positive then l.atom else -(l.atom : ℤ)

def signedSort (c : Clause) : Clause :=
  c.insertionSort fun a b => signedCode a ≤ signedCode b

private theorem signedSort_holds {v : ℕ → Prop} (c : Clause) :
    (signedSort c).Holds v ↔ c.Holds v := by
  simp [signedSort, Clause.Holds]

def emitAnd (id : ℕ) (args : Clause) : List Clause :=
  ((signedSort args).map fun l => signedSort [neg id, l]) ++
    [signedSort (pos id :: args.map Lit.neg)]

def emitSome (id : ℕ) (args : Clause) : List Clause :=
  emitAnd id (args.map Lit.neg) ++ [[neg id]]

private theorem emitAnd_sound {v : ℕ → Prop} {id : ℕ} {args : Clause}
    (hdef : v id ↔ ∀ a ∈ args, a.Holds v) {c : Clause} (hc : c ∈ emitAnd id args) :
    c.Holds v := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    apply (signedSort_holds _).mpr
    exact andForward_holds id args l (by simpa [signedSort] using hl) hdef
  · have hc' : c = signedSort (pos id :: args.map Lit.neg) := by simpa using hc
    rw [hc', signedSort_holds]
    exact andBackward_holds id args hdef

private theorem emitSome_sound {v : ℕ → Prop} {id : ℕ} {args : Clause}
    (hdef : v id ↔ ∀ a ∈ args.map Lit.neg, a.Holds v)
    (hargs : args.Holds v) {c : Clause} (hc : c ∈ emitSome id args) :
    c.Holds v := by
  rcases List.mem_append.mp hc with hc | hc
  · exact emitAnd_sound hdef hc
  · have hc' : c = [neg id] := by simpa using hc
    rw [hc']
    exact requireSome_holds id args
      ⟨fun he l hl => hdef.mp he l.neg (List.mem_map_of_mem hl), fun he => by
        apply hdef.mpr
        intro l hl
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
        exact he a ha⟩ hargs

def RowMatches (id : ℕ) (a b : Form) : Prop :=
  arithmeticAtom id = true ∧ ∀ k, atomForm id k = (a - b) k

def AuxMatches (id : ℕ) (args : Clause) : Prop :=
  arithmeticAtom id = false ∧ id ≠ 1 ∧ auxiliaryArgs id = args ∧
    ∀ l ∈ args, ∀ k ∈ auxiliaryArgs l.atom, arithmeticAtom k.atom = true

instance (id : ℕ) (a b : Form) : Decidable (RowMatches id a b) := by
  unfold RowMatches
  infer_instance

instance (id : ℕ) (args : Clause) : Decidable (AuxMatches id args) := by
  unfold AuxMatches
  infer_instance

private theorem row_iff {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    {id : ℕ} {a b : Form} (h : RowMatches id a b) :
    certificateValuation p Y id ↔ linearLE p Y a b :=
  certificateValuation_linearLE p Y h.1 a b h.2

private theorem aux_iff {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    {id : ℕ} {args : Clause} (h : AuxMatches id args) :
    certificateValuation p Y id ↔ ∀ a ∈ args, a.Holds (certificateValuation p Y) := by
  rcases h with ⟨hArith, hId, hEq, hDepth⟩
  subst args
  exact certificateValuation_aux p Y hArith hId hDepth

private theorem positiveUnit {v : ℕ → Prop} {id : ℕ} (h : v id) :
    Clause.Holds v [pos id] :=
  ⟨pos id, by simp, by simpa [pos, Lit.Holds] using h⟩

private theorem negativeUnit {v : ℕ → Prop} {id : ℕ} (h : ¬ v id) :
    Clause.Holds v [neg id] :=
  ⟨neg id, by simp, by simpa [neg, Lit.Holds] using h⟩

structure Move where
  player : Player
  resource : Resource
  atom : ℕ

def Move.literal (move : Move) : Lit :=
  neg move.atom

/-- A precise description of one source group, in catalogue order. -/
inductive InputGroup where
  | truth
  | reward (upper : Bool) (id : ℕ)
  | order (i k : Player) (id : ℕ)
  | growth (j : Resource) (m : Mask) (i : Player) (id : ℕ)
  | contraction (j : Resource) (m : Mask) (i k : Player)
      (zx zeroz xz zzero left right either : ℕ)
  | profile (s : Profile) (moves : List Move) (someMove : ℕ)

def InputGroup.clauses : InputGroup → List Clause
  | .truth => [[pos 1]]
  | .reward _ id | .order _ _ id => [[pos id]]
  | .growth _ _ _ id => [[neg id]]
  | .contraction _ _ _ _ zx zeroz xz zzero left right either =>
      (emitAnd left [pos zx, pos zeroz] ++ emitAnd right [pos xz, pos zzero]) ++
        emitSome either [pos left, pos right]
  | .profile _ moves someMove => emitSome someMove (moves.map Move.literal)

def InputGroup.Matches : InputGroup → Prop
  | .truth => arithmeticAtom 1 = false
  | .reward upper id =>
      if upper then RowMatches id (rewardRow 1) (rewardRow 0)
      else RowMatches id (rewardRow 2) (rewardRow 1)
  | .order i k id =>
      i < k ∧ RowMatches id 0 (coalitionRow 0 {i} - coalitionRow 0 {k})
  | .growth j m i id =>
      let S := decodeMask m
      S.Nonempty ∧ i ∉ S ∧ RowMatches id (coalitionRow j (insert i S)) (coalitionRow j S)
  | .contraction j m i k zx zeroz xz zzero left right either =>
      let S := decodeMask m
      let x := coalitionRow j {i} - coalitionRow j {k}
      let z := coalitionRow j (insert i S) - coalitionRow j (insert k S)
      S.Nonempty ∧ i < k ∧ i ∉ S ∧ k ∉ S ∧
      RowMatches zx z x ∧ RowMatches zeroz 0 z ∧ RowMatches xz x z ∧ RowMatches zzero z 0 ∧
      AuxMatches left [pos zx, pos zeroz] ∧ AuxMatches right [pos xz, pos zzero] ∧
      AuxMatches either [neg left, neg right]
  | .profile s moves someMove =>
      (∀ i j, j ≠ s i → ∃ move ∈ moves, move.player = i ∧ move.resource = j) ∧
      (∀ m ∈ moves, RowMatches m.atom (scoreRow s m.player m.resource)
        (scoreRow s m.player (s m.player))) ∧
      AuxMatches someMove ((moves.map Move.literal).map Lit.neg)

instance (g : InputGroup) : Decidable g.Matches := by
  cases g <;> simp only [InputGroup.Matches] <;> infer_instance

attribute [local irreducible] atomForm arithmeticAtom auxiliaryArgs certificateValuation

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem InputGroup.sound {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) {input : InputGroup} (hm : input.Matches)
    {c : Clause} (hc : c ∈ input.clauses) :
    c.Holds (certificateValuation p Y) := by
  cases input with
  | truth =>
    have hc' : c = [pos 1] := by simpa [InputGroup.clauses] using hc
    rw [hc']
    apply positiveUnit
    change arithmeticAtom 1 = false at hm
    simp [certificateValuation, extendValuation, hm]
  | reward upper id =>
    have hc' : c = [pos id] := by simpa [InputGroup.clauses] using hc
    rw [hc']
    apply positiveUnit
    cases upper
    · change RowMatches id (rewardRow 2) (rewardRow 1) at hm
      exact (row_iff (p := p) (Y := Y) hm).mpr (initial_rewards h).1
    · change RowMatches id (rewardRow 1) (rewardRow 0) at hm
      exact (row_iff (p := p) (Y := Y) hm).mpr (initial_rewards h).2
  | order i k id =>
    have hc' : c = [pos id] := by simpa [InputGroup.clauses] using hc
    rw [hc']
    exact positiveUnit
      ((row_iff (p := p) (Y := Y) (id := id) hm.2).mpr (initial_weights h i k hm.1))
  | growth j m i id =>
    have hc' : c = [neg id] := by simpa [InputGroup.clauses] using hc
    rw [hc']
    exact negativeUnit fun hv => initial_growth h j (decodeMask m) i hm.1 hm.2.1
      ((row_iff (p := p) (Y := Y) (id := id) hm.2.2).mp hv)
  | contraction j m i k zx zeroz xz zzero left right either =>
    rcases hm with ⟨hS, hik, hi, hk, hzx, hzeroz, hxz, hzzero, hleft, hright, heither⟩
    have hleftDef := aux_iff (p := p) (Y := Y) hleft
    have hrightDef := aux_iff (p := p) (Y := Y) hright
    have heitherDef := aux_iff (p := p) (Y := Y) heither
    have hargs : Clause.Holds (certificateValuation p Y) [pos left, pos right] := by
      rcases initial_contraction h j (decodeMask m) i k hS hik hi hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨pos left, by simp, ?_⟩
        change certificateValuation p Y left
        apply hleftDef.mpr
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · simpa [pos, Lit.Holds] using (row_iff (p := p) (Y := Y) (id := zx) hzx).mpr ha
        · have hl' : l = pos zeroz := by simpa using hl
          simpa [hl', pos, Lit.Holds] using (row_iff (p := p) (Y := Y) (id := zeroz) hzeroz).mpr hb
      · refine ⟨pos right, by simp, ?_⟩
        change certificateValuation p Y right
        apply hrightDef.mpr
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · simpa [pos, Lit.Holds] using (row_iff (p := p) (Y := Y) (id := xz) hxz).mpr ha
        · have hl' : l = pos zzero := by simpa using hl
          simpa [hl', pos, Lit.Holds] using (row_iff (p := p) (Y := Y) (id := zzero) hzzero).mpr hb
    change c ∈ (emitAnd left [pos zx, pos zeroz] ++ emitAnd right [pos xz, pos zzero]) ++
      emitSome either [pos left, pos right] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact emitAnd_sound hleftDef hc
      · exact emitAnd_sound hrightDef hc
    · exact emitSome_sound heitherDef hargs hc
  | profile s moves someMove =>
    rcases hm with ⟨hcoverage, hrows, hdefine⟩
    obtain ⟨i, j, hne, hbetter⟩ := initial_profile h s
    obtain ⟨move, hmem, hplayer, hresource⟩ := hcoverage i j hne
    have hline := hrows move hmem
    rw [hplayer, hresource] at hline
    have hliteral : move.literal.Holds (certificateValuation p Y) := by
      have hnot : ¬ certificateValuation p Y move.atom := fun hv =>
        hbetter ((row_iff (p := p) (Y := Y) (id := move.atom) hline).mp hv)
      simpa [Move.literal, neg, Lit.Holds] using hnot
    exact emitSome_sound (aux_iff hdefine)
      ⟨move.literal, List.mem_map_of_mem hmem, hliteral⟩ hc

end Ponds.FourPlayersThree
