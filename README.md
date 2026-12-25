[**По-русски**](README.ru.md) · English

# Pure Nash equilibria under proportional resource sharing

**Mikhail Sukhorukov** · Research preprints and computational proofs · 25 December 2026

**With four or more resources, the smallest counterexample has exactly five players.** Up to four players, a pure Nash equilibrium exists for any number of shared resources. For every number of players from five onward and every number of resources from four onward, some game has no equilibrium. The case of three resources and six or more players remains open in this work.

**[Lean 4 proofs](lean/README.md).** With three shared resources, equilibrium exists for [four](lean/FourPlayersThreeVerified.lean) and [five](lean/FivePlayersThreeVerified.lean) players. The [four-player theorem](lean/FourPlayersManyVerified.lean) also covers every finite number of resources greater than three. [Axiom reports](lean/checks/).

[New paper (PDF)](en/Sukhorukov-threshold.pdf) · [Explore the moves](en/Sukhorukov-threshold.html) · [Download paper and data](https://raw.githubusercontent.com/miqha/vibemathing-ponds-proof/main/threshold.zip) · [Reproduce the checks](supplement/threshold/README.md)

**Main counterexample.** In this game with five players and four resources, every weight and reward has one significant digit. [The table and proof by hand](en/Sukhorukov-threshold.pdf#page=5) fit on one page (Section 5.1).

[Appendix A](en/Sukhorukov-threshold.pdf#page=8) gives a separate exhaustive proof. It checks all 15 unilateral moves at each of the 1,024 profiles. [All 15,360 moves](supplement/threshold/witnesses/main-all.csv) · [One best move per profile](supplement/threshold/witnesses/main.csv) · [Verification script](supplement/threshold/check_moves.py)

[Short paper (PDF)](en/Sukhorukov-short.pdf) · [Full paper (PDF)](en/Sukhorukov-Preprint.pdf) · [Companion paper (PDF)](en/Sukhorukov-Notes.pdf) · [Check the proofs](supplement/README.md)

## Reading guide

[Download the bilingual reading pack](https://raw.githubusercontent.com/miqha/vibemathing-ponds-proof/main/reading.zip) for the papers and interactive pages without the large proof traces. Extract the archive and open **`en/index.html`** or **`ru/index.html`** in a browser. To go straight to the proof map, open `en/Sukhorukov-short.html`. The diagrams, examples and PDF links work offline. On GitHub an HTML file opens as source code.

| Material | English | Русский |
|---|---|---|
| Five-player threshold, 8 pages | [PDF](en/Sukhorukov-threshold.pdf) · [TeX](en/Sukhorukov-threshold.tex) · [HTML](en/Sukhorukov-threshold.html) | [PDF](ru/Sukhorukov-threshold.pdf) · [TeX](ru/Sukhorukov-threshold.tex) · [HTML](ru/Sukhorukov-threshold.html) |
| Illustrated introduction, playable example and research timeline | [Overview](en/index.html) | [Обзор](ru/index.html) |
| Proof dependencies, key ideas and page links | [Proof map](en/Sukhorukov-short.html) | [Схема доказательств](ru/Sukhorukov-short.html) |
| Short paper, 15 pages | [PDF](en/Sukhorukov-short.pdf) · [TeX](en/Sukhorukov-short.tex) | [PDF](ru/Sukhorukov-short.pdf) · [TeX](ru/Sukhorukov-short.tex) |
| Full paper with proofs and extensions | [PDF](en/Sukhorukov-Preprint.pdf) · [TeX](en/Sukhorukov-Preprint.tex) | [PDF](ru/Sukhorukov-Preprint.pdf) · [TeX](ru/Sukhorukov-Preprint.tex) |
| Additional results, alternative proofs and limiting cases | [PDF](en/Sukhorukov-Notes.pdf) · [TeX](en/Sukhorukov-Notes.tex) | [PDF](ru/Sukhorukov-Notes.pdf) · [TeX](ru/Sukhorukov-Notes.tex) |
| Supporting arguments for the companion paper | [Detailed proofs](en/details/) | [Подробные доказательства](ru/details/) |
| Programs, reference outputs and certificates | [Instructions](supplement/README.md) | [Инструкции](supplement/README.ru.md) |

## The game

Each player $i$ chooses one resource $j$. Its reward $r_j>0$ is divided in proportion to the weights $w_{ij}>0$ of its users. Weights can vary independently across players and resources. At a profile $s$, write $L_j(s)=\sum_{h:s_h=j}w_{hj}$. A player on $j$ receives $r_jw_{ij}/L_j(s)$. A pure Nash equilibrium is a profile in which every player weakly prefers staying to switching. For every $i$ and every $k\ne s_i$ this means

$$
\frac{r_{s_i}w_{i,s_i}}{L_{s_i}(s)}
\ge
\frac{r_k w_{ik}}{L_k(s)+w_{ik}}.
$$

The entering player's own weight appears in the new denominator. In the main question every resource is available to everyone and there are no background loads.

## What the papers establish

| Resources | Players | Result and proof |
|---|---|---|
| Any | 1–4 | Equilibrium always exists. The four-player proof checks 38,913 leaves of a comparison tree. |
| 4 or more | 5 or more | Counterexamples exist at every such size. A proof by hand covers the main example and its extension to all these sizes. |
| 3 | 1–3 | Existence follows from earlier work on project games. |
| 3 | 4 | An analytic proof covers arbitrary positive weights and rewards. The full paper also treats individual menus and nonnegative background loads. |
| 3 | 5 | Existence for full menus and zero background loads. The argument reduces a putative counterexample to finitely many systems of necessary inequalities. The verifier replays 103 certificates of infeasibility. |
| 3 | Arbitrary | Sufficient conditions include menus of size at most two, conditions on the graph of pairwise weight comparisons, and several classes of proportional or constant weight columns. Each theorem specifies its own hypotheses. |
| 4 or more | 6 | A rational example with four resources has a strict improvement at every profile. Adding resources with sufficiently small rewards preserves nonexistence. |

The full paper also gives bounds on weight dispersion and a neighborhood of each positive rank-one weight matrix for arbitrary resource counts. The companion paper studies repeated rows, the boundary of existence, limiting regimes, and the relation between individual menus and unrestricted access. The supporting proofs include [two populations](en/details/two_populations.md), [one scarce type](en/details/one-scarce-type.md), [a separate five-player certificate](en/details/five-certificate.pdf) and [a quadratic volume bound](en/details/explicit-quadratic-volume.md).

## The earlier six-player example and priority

> I found the four-resource counterexample independently of Yakov Zhukov. At the time I had seen only the announcement that such a counterexample exists. I had not seen Zhukov's construction. I make no claim to scientific priority for this counterexample.
>
> — Mikhail Sukhorukov

The [HSE seminar program](https://game.hse.ru/en/internal_seminar/) lists Yakov Zhukov's talk *Four Schools Are Enough: Non-Existence of Pure Nash Equilibrium in the Discrete Ponds Dilemma* on 1 September 2026. We make no assertion about whether the two constructions coincide. The program gives no player count. The new preprint makes no priority claim.

## Reproducing the results

For the new paper only Python 3.10+ and its standard library are needed. From the repository root run

```sh
python3 -B supplement/threshold/run.py
```

The [guide](supplement/threshold/README.md) explains the independent tree replay, the four best-move tables, the full list of moves for the main example and the game generator. The commands below cover the earlier paper and the complete suite.

The standalone [counterexample checker](supplement/experiments/short1217/check_four.py) needs only Python 3.10+ and its standard library. The complete suite also needs a C++17 compiler available as `c++`. From the repository root, with assertions enabled, run

```sh
python3 -B supplement/experiments/short1217/check_four.py
python3 -B supplement/run_checks.py --jobs 3
```

The first command checks 4,096 profiles and 73,728 deviations. The smallest, over profiles, of the best deviation gains is **2/475**. The second runs the full suite in a temporary directory. Z3 was used to find certificates. Replay uses the included checkers and requires no solver. See the [verification guide](supplement/README.md) for individual steps, expected output and limits of the checks.

To rebuild the PDFs, run the following in `en/` or `ru/` with Tectonic. Keep the chapter files in the same directory. XeLaTeX with repeated passes also works. The supplied PDFs use Times New Roman. Libertinus Serif is the fallback and may change pagination.

```sh
tectonic Sukhorukov-threshold.tex
tectonic Sukhorukov-short.tex
tectonic Sukhorukov-Preprint.tex
tectonic Sukhorukov-Notes.tex
```

[SHA256SUMS](SHA256SUMS) covers the release files other than the manifest itself. From the full repository run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.

## Authorship and verification status

Mikhail Sukhorukov formulated the research question, set priorities, directed the work, wrote prompts and revised the research plan. Language models, including those used through Codex, ChatGPT and Claude Code, proposed conjectures, searched for counterexamples, developed proofs, implemented the checks, and helped write and translate the texts. Separate AI sessions reviewed arguments and replayed the certificates. The illustrated introduction records the history and the scope of the activity estimates.

Independent human expert review of the preprints is pending. For the [three existence results](lean/README.md), Lean checks the reduction from the game, coverage of the cases and the certificates. The papers and [supplement](supplement/threshold/README.md) give separate arguments for the counterexamples and their extension to larger games. The Russian texts are the source for the English translations.

## Background and citation

- V. Bilò, L. Gourvès and J. Monnot, [*Project games*](https://doi.org/10.1016/j.tcs.2022.10.043), Theoretical Computer Science 940 (2023), 97–111.
- V. Gusev, A. Nesterov, M. Reshetov and A. Suzdaltsev, [*The existence of a pure-strategy Nash equilibrium in a discrete ponds dilemma*](https://doi.org/10.1016/j.geb.2024.06.001), Games and Economic Behavior 147 (2024), 38–51.

Suggested citation for the full paper — Mikhail Sukhorukov. *Pure Nash Equilibria under Proportional Resource Sharing*. Preprint, 20 December 2026, revised 25 December 2026. [Repository](https://github.com/miqha/vibemathing-ponds-proof). For a specific computation, include the Git commit identifier.

Suggested citation for the new paper — Mikhail Sukhorukov. [*The Five-Player Threshold in the Discrete Ponds Dilemma with Four or More Resources*](en/Sukhorukov-threshold.pdf). Preprint, 21 December 2026, revised 25 December 2026.
