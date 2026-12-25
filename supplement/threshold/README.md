[По-русски](README.ru.md) · [Paper](../../en/Sukhorukov-threshold.pdf) · [Guide](../../en/Sukhorukov-threshold.html)

# The five-player threshold

These files accompany Mikhail Sukhorukov’s preprint, revised on 22 December 2026. Each player chooses one resource from the same finite set. All rewards and all player-resource weights are strictly positive. There are no background loads. The threshold is for **each fixed number of resources at least four**. The case of three resources and six or more players is outside the result.

## Main counterexample and exhaustive proof

[Section 5.1, proof by hand](../../en/Sukhorukov-threshold.pdf#page=5) · [All 15,360 moves](witnesses/main-all.csv) · [One best move per profile](witnesses/main.csv)

| Player | A | B | C | D |
|---|---:|---:|---:|---:|
| **Reward** | **4** | **5** | **3** | **4** |
| x | 10 | 1 | 200 | 1 |
| y | 1 | 8 | 9 | 1 |
| z | 1 | 30 | 1 | 300 |
| v | 3 | 1 | 1 | 3 |
| h | 4 | 7 | 1 | 1 |

Section 5.1 proves nonexistence by hand. For a separate computational proof, run this command from the root of the repository or the extracted archive with Python 3.10 or later.

```sh
python3 -B supplement/threshold/check_moves.py
```

Each word of length five over A, B, C, D records the choices of x, y, z, v, h in order. The 1,024 words cover all profiles. Replacing one letter by one of the three others gives exactly 15 unilateral moves per word. For a move by player $i$ from $j$ to $k$, [check_moves.py](check_moves.py) compares the old and new payoffs by the sign of

$$
r_k w_{ik} L_j - r_j w_{ij}(L_k+w_{ik}).
$$

The omitted denominator $L_j(L_k+w_{ik})$ is positive, including when $k$ is empty. The program checks every row of the full table and verifies that the shorter table gives a maximizing move at each profile. Missing or duplicate moves fail the check. Of all moves, 7,501 increase the payoff, 358 leave it unchanged and 7,501 decrease it. Crucially, **each** profile has a positive maximum. The smallest maximum is $25/1919$, attained only at CBBDA. Player z moves from B to D and gains $400/101-75/19$.

[examples.py](examples.py) independently evaluates the two profiles of each move with rational arithmetic and compares the resulting tables byte for byte with the supplied files. To regenerate the CSV files, run it with `--write`.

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
python3 -B supplement/threshold/check_moves.py
```

## Four players, Sections 2–4

[check.py](check.py) rules out a game without equilibrium for four players and four resources by enumerating comparisons. The proof in Section 2 reduces all other sizes of Theorem 1 to this case, handles payoff ties and explains which moves can be dropped.

* Resources are numbered 0–3 by decreasing reward. Players are numbered 0–3 by decreasing weight on resource 0. Expression IDs 0–3 denote rewards and 4–6 denote half-rewards. An entry `[j,i,S,v]` in [objects.json](tree/objects.json) assigns ID `v` to the payoff on resource `j` of player `i` in the group encoded by the bits of `S`. The group includes the player. A singleton uses the reward ID.
* Each ordered pair `[a,b]` means that expression `a` exceeds expression `b`. The 75 lists in `profiles` contain 536 occurrences of possible improvements. Each list must contain a true comparison if the game has no equilibrium.
* [trace.json](tree/trace.json) records the tree in preorder. A `split` is followed by the chosen comparison, its subtree, the reverse comparison and its subtree. A `forced` step has one comparison and one subtree. Each of the 38,913 leaves is a stable profile (24,155), a strict order cycle (4,711), a product contradiction (8,569) or a ratio contradiction (1,478).
* [replay.py](replay.py) reads both data files without importing the search program. It reconstructs the move lists, checks signs of polynomial differences and identities of factors, and verifies the steps, both children of each split and the end of the stream. Its order closure and product matching are implemented separately. The ratio inequality and reduction are proved in the paper. [extract.py](extract.py) records the decisions of the search program.

## Five players and beyond, Sections 5–6

Section 6.1 extends the main example to all $n\ge5$ and $m\ge4$. It uses the largest reward $R=5$ and the largest column sum of weights $Q=306$. Section 5.2 retains the earlier family and its proof by hand for every real parameter in the stated interval. To produce JSON for seven players and six resources, run

```sh
python3 -B supplement/threshold/construct.py 7 6
```

[construct.py](construct.py) takes the number of players first, then the number of resources. It clears denominators and outputs positive integers. Use an arbitrary-precision integer reader for large values. The first five players are x, y, z, v, h and the first four resources are A, B, C, D.

[examples.py](examples.py) uses rational arithmetic to recompute the best unilateral move at each profile. Each table lists a maximizing player, the destination, both payoffs and the gain. For each of the 1,024 profiles there are 15 moves. A strictly positive minimum over profiles rules out equilibrium.

| Game | Minimum best gain | Profile | Witnesses |
|---|---:|---|---|
| Section 5.1, main example | 25/1919 | CBBDA | [CSV](witnesses/main.csv) |
| Section 5.2 at e = 1/1000 | 100/101 | ACBDA | [CSV](witnesses/square.csv) |
| Section 6.2, I | 5/1826 | ACBDA | [CSV](witnesses/I.csv) |
| Section 6.2, II | 1/4 | CBDAB | [CSV](witnesses/II.csv) |

For the whole interval the script checks sufficient sign conditions for quadratic polynomials obtained by clearing denominators. Appendix A explains why the 7,668 certified moves include a profitable move at every profile. The two auxiliary evaluations outside the interval concern the polynomials alone.

## Verification status

This is a computer-assisted proof of Theorem 1. Theorem 2 is proved by hand. Separate AI sessions reviewed the arguments, replayed the tree and checked the examples. No human expert has reviewed the work. The [Lean proof](https://github.com/miqha/vibemathing-ponds-proof/blob/5469c53a2a226f31748cdec1250fc7a607fa2101/lean/README.md) covers Theorem 1 for four players and any finite number of resources at least four. See Appendix B. No priority claim is made. See Section 7 for the earlier announcement and its scope.
