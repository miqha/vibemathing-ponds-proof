[По-русски](README.ru.md) · [Paper](../../en/Sukhorukov-threshold.pdf) · [Guide](../../en/Sukhorukov-threshold.html)

# The five-player threshold

These files support the preprint of 21 December 2026 by Mikhail Sukhorukov. Each player chooses one resource from the same finite set. All rewards and all player-resource weights are strictly positive. There are no background loads. The threshold is for **each fixed number of resources at least four**. The case of three resources and six or more players is outside the result.

## Run the checks

Use Python 3.10 or later, standard library only. Run these commands from the **repository root** or the root of the standalone archive with assertions enabled. Omit `-O` and `-OO`.

```sh
python3 -B supplement/threshold/run.py
```

[Expected output](expected.txt) ends in `PASS threshold`. The proof uses no external solver. The runner also regenerates the data in a temporary directory. If serialization differs, it invokes the independent verifier on the regenerated tree as well. To inspect the individual stages, run

```sh
python3 -B supplement/threshold/check.py
python3 -B supplement/threshold/replay.py
python3 -B supplement/threshold/examples.py
```

## Four players, Sections 2–4

[check.py](check.py) rules out a game without equilibrium for four players and four resources by enumerating comparisons. The proof in Section 2 reduces all other sizes of Theorem 1 to this case, handles payoff ties and explains which moves can be dropped.

* Resources are numbered 0–3 by decreasing reward. Players are numbered 0–3 by decreasing weight on resource 0. Expression IDs 0–3 denote rewards and 4–6 denote half-rewards. An entry `[j,i,S,v]` in [objects.json](tree/objects.json) assigns ID `v` to the payoff on resource `j` of player `i` in the group encoded by the bits of `S`. The group includes the player. A singleton uses the reward ID.
* Each ordered pair `[a,b]` means that expression `a` exceeds expression `b`. The 75 lists in `profiles` contain 536 occurrences of possible improvements. Each list must contain a true comparison if the game has no equilibrium.
* [trace.json](tree/trace.json) records the tree in preorder. A `split` is followed by the chosen comparison, its subtree, the reverse comparison and its subtree. A `forced` step has one comparison and one subtree. Each of the 38,913 leaves is a stable profile (24,155), a strict order cycle (4,711), a product contradiction (8,569) or a ratio contradiction (1,478).
* [replay.py](replay.py) reads both data files without importing the search program. It reconstructs the move lists, checks signs of polynomial differences and identities of factors, and verifies the steps, both children of each split and the end of the stream. Its order closure and product matching are implemented separately. The ratio inequality and reduction are proved in the paper. [extract.py](extract.py) records the decisions of the search program.

## Five players and beyond, Sections 5–6

The family in Section 5 has a proof by hand for every real parameter in the stated interval. Section 6.1 extends it to every larger size using a rational lower bound on strict gains. To produce JSON for seven players and six resources, for example, run

```sh
python3 -B supplement/threshold/construct.py 7 6
```

[construct.py](construct.py) takes the number of players first, then the number of resources. It clears denominators and outputs positive integers. Use an arbitrary-precision integer reader for large values. The first five players are x, y, z, v, h and the first four resources are A, B, C, D.

[examples.py](examples.py) uses rational arithmetic to recompute the best unilateral move at each profile. Each table lists a maximizing player, the destination, both payoffs and the gain. For each of the 1,024 profiles there are 15 moves. A strictly positive minimum over profiles rules out equilibrium.

| Game | Minimum best gain | Profile | Witnesses |
|---|---:|---|---|
| Section 5 at e = 1/1000 | 100/101 | ACBDA | [CSV](witnesses/square.csv) |
| Section 6.2, I | 5/1826 | ACBDA | [CSV](witnesses/I.csv) |
| Section 6.2, II | 1/4 | CBDAB | [CSV](witnesses/II.csv) |

For the whole interval the script checks sufficient sign conditions for quadratic polynomials obtained by clearing denominators. Appendix A explains why the 7,668 certified moves include a profitable move at every profile. The two auxiliary evaluations outside the interval concern the polynomials alone.

## Verification status

This is a computer-assisted proof of Theorem 1. Theorem 2 is proved by hand. Separate AI sessions reviewed the arguments, replayed the tree and checked the examples. No human expert has reviewed the work. There is no end-to-end formalization in Lean. No priority claim is made. See Section 7 for the earlier announcement and its scope.
