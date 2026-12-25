import FiveMenuShapes

/-!
The source formula for a pin, single deletion or double deletion is a disjunction over
profiles. Each branch requires strict losses for all surviving deviations
and a gain for at least one of the removed actions.
-/

namespace Ponds.Menus.FiveLog

inductive Restriction where
  | pin (i : Player) (a : Resource)
  | remove (i : Player) (a : Resource)
  | double (i : Player) (a : Resource) (k : Player) (b : Resource)

def Restriction.Valid (M : Menu 5) : Restriction → Prop
  | .pin i j => j ∈ M i
  | .remove i _ => i ∈ full M
  | .double i _ k _ => i ∈ full M ∧ k ∈ full M ∧ i ≠ k

instance (M : Menu 5) (r : Restriction) : Decidable (r.Valid M) := by
  cases r <;> unfold Restriction.Valid <;> infer_instance

def Restriction.small (M : Menu 5) : Restriction → Menu 5
  | .pin i j => Function.update M i {j}
  | .remove i j => cut M i j
  | .double i j k l => cut (cut M i j) k l

private def choices (A : Finset Resource) : List Resource :=
  (List.finRange 3).filter fun j => decide (j ∈ A)

def profiles (N : Menu 5) : List Profile :=
  (choices (N 0)).flatMap fun a =>
    (choices (N 1)).flatMap fun b =>
      (choices (N 2)).flatMap fun c =>
        (choices (N 3)).flatMap fun d =>
          (choices (N 4)).map fun e => ![a,b,c,d,e]

theorem profiles_complete {N : Menu 5} {s : Profile} (hs : ∀ i, s i ∈ N i) :
    s ∈ profiles N := by
  have hm (i) : s i ∈ choices (N i) := by simp [choices, hs i]
  exact List.mem_flatMap.mpr ⟨_, hm 0, List.mem_flatMap.mpr ⟨_, hm 1,
    List.mem_flatMap.mpr ⟨_, hm 2, List.mem_flatMap.mpr ⟨_, hm 3,
      List.mem_map.mpr ⟨_, hm 4, by funext i; fin_cases i <;> rfl⟩⟩⟩⟩⟩

private def loss (s : Profile) (ij : Player × Resource) : Row :=
  opposite (gain s ij.1 ij.2)

private def restored (M N : Menu 5) (s : Profile) : List Row :=
  ((deviations M s).filter fun ij => decide (ij.2 ∉ N ij.1)).map fun ij => gain s ij.1 ij.2

def branch (M N : Menu 5) (s : Profile) : List (List Row) :=
  (deviations N s).map (fun ij => [loss s ij]) ++ [restored M N s]

def Restriction.alternatives (M : Menu 5) (r : Restriction) : List (List (List Row)) :=
  (profiles (r.small M)).map (branch M (r.small M))

def Feasible (x : Point) (alts : List (List (List Row))) : Prop :=
  ∃ b ∈ alts, ∀ rs ∈ b, Positive x rs

structure Necessary (c : Codes 5) (x : Point) : Prop where
  simple : ∀ a : Shape, a.Valid c → Positive x (a.comparisons c)
  restricted : ∀ r : Restriction, r.Valid (rows c) → Feasible x (r.alternatives (rows c))

theorem witness_branch {g : Game 5 3}
    {M N : Menu 5} {s : Profile} (h : Witness g 0 M N s) :
    ∀ rs ∈ branch M N s, Positive (coordinates g) rs := by
  intro rs hrs
  rcases List.mem_append.mp hrs with stay | win
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp stay
    obtain ⟨hj, hne⟩ := mem_deviations.mp hij
    have hl := gain_negative g hne (h.stay i j hj hne)
    exact ⟨_, List.mem_singleton_self _, by simpa [loss, opposite] using hl⟩
  · obtain rfl := List.mem_singleton.mp win
    obtain ⟨i, j, hj, hout, hgain⟩ := h.improve
    have hne : j ≠ s i := fun he => hout (he.symm ▸ h.allowed i)
    exact ⟨gain s i j, List.mem_map.mpr ⟨(i, j), List.mem_filter.mpr
      ⟨mem_deviations.mpr ⟨hj, hne⟩, decide_eq_true hout⟩, rfl⟩, gain_positive g hne hgain⟩

theorem necessary_of_obstruction {g : Game 5 3}
    {c : Codes 5} (ord : Ordered g c) (obs : Obstruction g 0 (rows c)) :
    Necessary c (coordinates g) := by
  refine ⟨basic g ord obs, ?_⟩
  intro r hr
  have ex : ∃ s, Witness g 0 (rows c) (r.small (rows c)) s := by
    cases r with
    | pin i j => exact obs.pin i j hr
    | remove i j => exact obs.one i hr j
    | double i j k l =>
      obtain ⟨hi, hk, hne⟩ := hr
      exact obs.two i hi k hk hne j l
  obtain ⟨s, hs⟩ := ex
  exact ⟨_, List.mem_map.mpr ⟨s, profiles_complete hs.allowed, rfl⟩, witness_branch hs⟩

end Ponds.Menus.FiveLog
