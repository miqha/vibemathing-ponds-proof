[По-русски](README.ru.md) · [Papers](../README.md)

# Lean proofs for the discrete ponds dilemma

Each theorem proves the existence of a pure Nash equilibrium for **all positive real rewards and player–resource weights**. In [Model.lean](Model.lean) each player can choose any resource and there are no background loads. The payoff after a switch includes the entrant's own weight in the denominator. One profile must satisfy every deviation inequality, with ties allowed.

| Players | Resources | Declaration and proof | Axiom report |
| --- | --- | --- | --- |
| 4 | 3 | [`Ponds.fourPlayersThreeResources`](FourPlayersThreeVerified.lean) | [Output](checks/CheckFourPlayersThreeAxioms.txt) |
| 5 | 3 | [`Ponds.fivePlayersThreeResources`](FivePlayersThreeVerified.lean) | [Output](checks/CheckFivePlayersThreeAxioms.txt) |
| 4 | Every finite `m > 3` | [`Ponds.fourPlayersManyResources`](FourPlayersManyVerified.lean) | [Output](checks/CheckFourPlayersManyAxioms.txt) |

The first two results correspond to Theorems 1 and 2 of the [short paper](../en/Sukhorukov-short.pdf). The third covers the four-player case of Theorem 1 of the [threshold paper](../en/Sukhorukov-threshold.pdf) for every finite number of resources at least four. The counterexamples in Theorem 2 have a [separate proof and computational checks](../supplement/threshold/README.md).

## Reproduce the proofs

Start from a fresh checkout with Git and Elan available. The project pins [Lean 4.19.0](lean-toolchain) and [Mathlib and its dependencies](lake-manifest.json). Run these commands from the repository root in order. After the cache step you may choose any of the three build and check pairs. The default target builds supporting lemmas. Each pair below explicitly builds the corresponding final theorem.

```sh
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get

lake build FourPlayersThreeVerified
lake env lean -j1 CheckFourPlayersThreeAxioms.lean

lake build FourPlayersManyVerified
lake env lean -j1 CheckFourPlayersManyAxioms.lean

lake build FivePlayersThreeVerified
lake env lean -j1 CheckFivePlayersThreeAxioms.lean
```

The five-player proof is the largest. It checks eight restricted-menu templates and all 80 final cases and can take many hours. Repeating the same build command reuses completed modules. All certificate tables used in the proofs are included as Lean sources. Paths in source comments refer to the development workspace and the programs that generated these tables.

To reproduce the three additional axiom reports, run the following in `lean/` after the three builds.

```sh
lake build PondsProofs
lake env lean -j1 CheckAxioms.lean
lake env lean -j1 CheckFiveFinalOppositeAxioms.lean
lake env lean -j1 CheckFiveFinalChangeAxioms.lean
```

## What Lean checked

The [four-player proof on three resources](FourPlayersThree.lean) derives necessary inequalities from a hypothetical counterexample. For more resources the proof [keeps four resources with the largest rewards](FourPlayersMany.lean), then [reduces the square case](FourPlayersManySystem.lean) to 75 profiles and 536 candidate moves. Lean checks the derivation of the inequalities and the certificates of inconsistency.

For five players, [fixing one player](FourPlayersBackgroundsVerified.lean) gives a four-player game with background loads. [Restricted menus](FiveThreeFull.lean) supply the remaining hypotheses. [Coverage](FiveFinalCoverage.lean) reduces a possible obstruction to [AAABC](FiveTripleVerified.lean) or one of four lists with [2](FiveFinalLow.lean), [19](FiveFinalOpposite.lean), [21](FiveFinalReturn.lean) and [37](FiveFinalChange.lean) cases. The formalization also proves [existence for arbitrary player counts on three resources with menus of size at most two](PairSelectionVerified.lean).

A clean project build ran on 23–25 December 2026. The [six reports](checks/) reproduce Lean's output from the final checks. For all 87 declarations, including the three final theorems, `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. The axiom sets include transitive proof dependencies. The [repository checksums](../SHA256SUMS) identify the source files in this release.

Mikhail Sukhorukov directed the research. AI models assisted with the proofs, Lean formalization and verification. Independent human expert review is pending.
