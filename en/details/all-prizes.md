[Русский](../../ru/details/all-prizes.md) / [English](../../en/details/all-prizes.md)

# Equilibria on rays for all rewards and a necessary product comparison in any counterexample

The product comparison proved here is used in the [quadratic volume estimate](explicit-quadratic-volume.md).

Fix any finite set of $n$ players in the [original game](../Sukhorukov-Preprint.pdf). Each player chooses one of three resources. All rewards and weights are positive and background loads are zero. All equilibrium comparisons include the entrant's full weight.

## Uniformity in every positive reward vector

Let the $3n$ real entries of $a$ be jointly linearly independent over $\mathbb Q$. For any sequence $t_m\to\infty$ and any positive matrices with

$$
\log w_{ij}^{(m)}/\log t_m\longrightarrow a_{ij},
$$

there is an index after which **every** positive reward vector, with no bound on its spread, admits a pure equilibrium on each matrix of the sequence. Multiplicative errors in the weights can vary as $t_m^{o(1)}$. In particular there is an open neighborhood $U$ of $a$ in exponent space and a single finite $T$ such that every physical matrix $w_{ij}=t^{v_{ij}}$ with $v\in U$, $t>T$, admits an equilibrium for every positive reward vector. The exponents $v$ in this neighborhood need not themselves be rationally independent.

Choose a putative failing subsequence and at each index choose failing rewards, normalized so the largest is one. By taking a subsequence fix a resource $A$ with largest reward. By choosing $A$ each player can guarantee at least the ratio of their own weight to the sum of *all* weights in column $A$. Therefore if the smallest reward is below $g_m=\min_i w_{iA}^{(m)}/\sum_iw_{iA}^{(m)}$, take a two-site equilibrium on the two higher-reward sites. Such an equilibrium exists by the theorem on menus of size at most two in the [preprint](../Sukhorukov-Preprint.pdf). Each chosen payoff is at least $g_m$ so this is a full equilibrium. At a putative counterexample all rewards lie between $g_m$ and one. Since the finite column exponents converge to real numbers, $-\log g_m/\log t_m$ is bounded. Pass to a subsequence on which all reward exponents have finite limits and relabel sites in descending limiting order.

If all three limiting exponents differ, apply [the three distinct orders](resonant.md). If only the highest is distinct, apply [the common lower order](resonant-low.md). If only the lowest is distinct, use [the common higher order](resonant-high.md). It remains to justify the case in which all three limiting exponents agree. The actual reward spread is then $t_m^{o(1)}$. The proof of [the growing reward range](separated.md) uses exact monomials only in its conditional-followers lemma, in order to deduce that the retained weight graph factors from the limiting ties. Under the present independence hypothesis this graph has no cycles. A retained simple cycle would have the product of successive offer ratios tending to one. Backgrounds and rewards cancel from that product. Its logarithm divided by $\log t_m$ tends to the alternating sum of distinct entries of $a$, which is nonzero. This is a contradiction. On a forest, propagation from a root gives an exact factorization at every index for arbitrary weights. All other comparisons in that proof use only dominance of a strictly higher exponent over the finite sum of lower ones, the two owner comparisons, and the bound $r_{\max}/r_{\min}\le t_m^\gamma$ for some $\gamma$ strictly below the minimum within-column exponent gap. This bound holds here. More explicitly ratios of lower to higher weights are now bounded by $Ct_m^{-d'}$ for any fixed $d'$ strictly below the minimum within-column gap. Take $0<\gamma<d'$. This restores every estimate with a positive margin. Hence this case admits an equilibrium too.

The conclusion on the exponent neighborhood is a consequence of the sequential criterion. Otherwise for each $m$ choose one failing exponent matrix within distance $1/m$ of $a$ and one failing scale $t_m>m$. This contradicts the preceding argument. This is an existence theorem for a family of original games at every finite population.

## A finite-scale consequence for any possible counterexample

Give each pure profile one strictly improving move in a putative counterexample $(W,r)$, writing $f$ for this selection. An arc $e:j\to k$ with mover $i$ in profile $s$ has threshold

$$
T_e(W)=\frac{w_{ij}(L_k(s)+w_{ik})}{w_{ik}L_j(s)} .
$$

Its improvement means $r_k/r_j>T_e$. In the directed resource multigraph of $f$, on every simple cycle $C$ we consequently have $\prod_{e\in C}T_e<1$. Conversely if all these products are strictly below one, the finite system of strict differences of log rewards is feasible. Indeed add a small positive slack to each log threshold so that all cycle sums remain nonpositive, attach a zero-arc source, and take maximum path lengths to each vertex. This is the [resource-cycle criterion in Section S5.3](../Sukhorukov-Notes.pdf#page=15). This uses a cycle on resources, and imposes no assumption of a closed circuit of moves between actual profiles.

For a simple resource cycle $C$ of length $k=2,3$, form $F_C$ by clearing its positive denominators in $\prod T_e-1$. It is a positive-side product minus a negative-side product. Each of the two products contains exactly one single weight times one inclusive coalition sum from each visited column. Each sum has at most $n$ terms. In either expanded product every formal monomial occurs once. Its identity recovers the single chosen summand at every site because the other factor at that site is fixed. Cancel identical monomials on opposite sides.

**Necessary condition.** In any failing game, for every such rule $f$, one of its simple cycles has terms on both sides after cancellation. Let $M_+,M_-$ be the largest values at the actual matrix of a remaining monomial on each side of that cycle. Then

$$
1\le M_+/M_- < n^k .
$$

Each term uses precisely two weights (possibly the same weight twice) from each site of the cycle. There are at most twelve player labels between the two terms. Merely finding such a pair does not establish that the game fails.

For the proof use natural logarithms and write $x=\log W$. Choose a rationally independent exponent array $a$ arbitrarily close to $x$, preserving every strict comparison at $W$ between the finitely many monomial values under consideration, evaluated as linear comparisons of log weights. This is possible by density of vectors independent over $\mathbb Q$. On the ray $e^{u a}$, for sufficiently large $u$, the theorem above guarantees an equilibrium for every reward vector. The same rule $f$ must therefore have a cycle whose product is at least one, or else some rewards would realize all its strict moves. By taking a subsequence fix one such cycle. Its cleared polynomial is not identically zero because its value at $W$ is strictly negative. All distinct surviving monomials at $a$ have different exponents. Its largest-exponent monomial has positive sign since the sum has nonnegative sign along an unbounded sequence. At $W$ this monomial is also maximal, possibly tied, because the perturbation preserved strict comparisons. The negative side must be nonempty there since $F_C(W)<0$. Thus $M_+\ge M_-$ while $M_+\le\sum_+ M < \sum_- M\le n^k M_-$. This proves the claimed finite test.

For example, consider positive weights $q^{m_{ij}}$ with $q\ge n^3$, whose array of integer exponents separates the exponent sums of distinct formal monomials using two factors in each of two or three columns. All such games have a pure equilibrium for **arbitrary** rewards. The condition ensures distinct surviving monomials differ by a factor at least $q$, contradicting the necessary condition for failure. Choosing the $m_{ij}$ to be distinct powers of 3 supplies a concrete family (each digit has multiplicity at most two). Arbitrary column scalings preserve this conclusion. For unrestricted matrices with comparable products the question remains open.
