[Русский](../../ru/details/separated.md) · [Arbitrary rewards](all-prizes.md)

# A growing prize range with independently ordered monomial weight columns

Fix a finite number of players and three shared resources. Write
$w_{ij}=c_{ij}t^{a_{ij}}$, with fixed $c_{ij}>0$ and real exponents. In each column assume all exponents are distinct. For $n\ge3$ let $d>0$ be the smallest gap of two exponents in one column. For every fixed $0<\gamma<d$, there is $t_0$ such that at **every** $t>t_0$, **every** positive prize vector with

$$
\max_j r_j/\min_j r_j\le t^\gamma
$$

has a pure equilibrium in the original game. Prizes may depend on $t$, including in a neighborhood shrinking to any tie, without any regularity. At smaller populations existence already holds for all parameters. The ordering by weight may differ in every column. No separation of exponents across different columns is assumed.

Argue by contradiction along a sequence of failing games with $t\to\infty$. All extractions below are from this sequence. A lower-ranked player weighs at most $C t^{-d}$ times a higher-ranked one on their common site, uniformly with fixed finite data. A resident above all its site companions receives at least $r_j/(1+nCt^{-d})$. A leader's move onto a site occupied by someone above it earns at most $r_{\max}Ct^{-d}=o(r_{\min})$.

## Conditional followers

Pin one leader on each site, so that every free player ranks below the pinned leader on each site. The three pinned players' cross-site ranks are unrestricted. Denote the pinned weights by $H_j$, and the free set by $F$. Conditional pure equilibria exist eventually along a subsequence. This statement even allows arbitrary positive varying prizes. At any assignment an offer to a free player $i$, including its own weight if entering or staying, lies between $f_{ij}/(1+nCt^{-d})$ and $f_{ij}$, where $f_{ij}=r_jw_{ij}/H_j$. Extract limits of all $f_{ij}/\max_k f_{ik}\in[0,1]$. Retain for $i$ the nonempty list $J_i$ where the limit equals one. Every retained option beats every omitted one strictly, at any assignment, eventually.

On the bipartite graph of free players and their retained sites, the weights factor **exactly** as $w_{ij}=z_i b_j$ on retained edges, for each $t$. Indeed, around any alternating cycle multiply the ratios of the two weights incident to each player, in consistent cyclic order. This equals the corresponding product of offer ratios, since prices and pinned weights cancel. It tends to one and is a single positive constant times a real power of $t$, hence is identically one. Propagating factors from a root on a spanning tree in each component yields the factorization on all edges. For assignments in the lists set $Z_j=\sum_{i\in F:s_i=j}z_i$, summing only free players. Minimize

$$
  \sum_j\frac{(H_j/b_j+Z_j)^2+\sum_{i\in F:s_i=j}z_i^2}{2r_j}.
$$

The inner sum is over free residents, and sites unused by the lists may be omitted. A move changes this potential by $z_i$ times the change of the cost $(H_j/b_j+Z_j)/r_j$ with the full entrant included. The utility of $i$ is its $z_i$ divided by that cost. A minimizer protects all free players. Since there are only finitely many leader placements we may obtain these responses simultaneously on one subsequence.

## Two groups of prizes separated by a fixed relative gap

Order prizes along a subsequence. Unless their full spread tends to one along a further subsequence, we can split the ordered sites into a singleton and a pair, with each prize of the higher group at least $1+\eta$ times each lower prize for some $\eta>0$. Inside the pair there is no restriction. Call the pair A,B and the singleton C. Fill higher groups first, taking the highest-ranked still available player on each singleton. If the two maxima in the available pool for A and B differ, take each on its site. Every remaining player is below all leaders. Moves by leaders to a lower group are unprofitable by the fixed gap, moves to an earlier higher group meet a superior leader, and moves inside the pair meet a superior leader. Apply the conditional lemma.

Otherwise $h$ maximizes both A and B in that pool. Write $a,b$ for the respective maxima in the pool after removing $h$. In assignment $s$ put $h$ on A, $b$ on B. In assignment $u$ put $a$ on A, $h$ on B. Complete C in prize-group order, denoting its occupant by $c_s,c_u$. In each placement supply an actual conditional equilibrium from the lemma. The only possible unprotected move is $h$'s move inside the pair. Let $E_j(x)$ be the weight of all occupants other than $h$ at site $j$ in placement $x$. We claim

$$
                    E_A(s)\le E_A(u),\qquad E_B(u)\le E_B(s).
$$


Prove the first assertion. If $a$ is absent from A in $s$, every non-$h$ occupant there has lower rank than $a$ and together they weigh less than $a$ eventually. If C was filled first its excluded owner is pinned there in both placements. Otherwise the A/B pool contained everyone. These observations justify the lower-rank claim in either order. If $a$ is present, then $a\ne b$ and $c_s\ne a$. In this case the leader in C under $u$ is at least as strong there as under $s$. If C is last, the old C candidate $c_s$ belongs to the new pool, since it is neither $h$ nor $a$. If C is first its leader is unchanged. For any previous A follower other than $a$, the pinned A weight falls from $w_{hA}$ to $w_{aA}$ by a factor tending to infinity. The pinned B weight increases and that on C does not decrease. Such a follower, if free in both placements, must still be on A by the offer bounds. Its A score in $s$ was within a factor $1+nCt^{-d}$ of every alternative. The only potentially newly pinned C player among those followers would be $b$. If the maximum for C changes although $c_s$ is eligible, the new maximum must be the newly eligible $b$. But $b$ was pinned on B in $s$. Thus every old A follower remains at A and $a$ itself is now pinned there. This proves the first inequality. Exchanging A and B proves the second. The inequalities include the possibility $a=b$ in the absence case.

The payoff to $h$ when seated on either site is consequently at least its payoff **entering that site from the other placement**. Choose the placement giving $h$ the larger of its two realized payoffs. It rejects the move, independently of the ratio of the two prizes.

## All three prize ratios tend to one

Normalize each column to sum one, and normalize the smallest prize to one. Column scaling preserves every payoff and every alternating-cycle weight product. A common rescaling of rewards preserves all payoff comparisons. The conditional lemma can be applied to the original monomials throughout. Each normalized column has a unique player, its owner, whose weight tends to one. If the three owners differ, put them at home, add conditional followers, and use the higher-occupant bound to protect each owner. For the remaining cases we use two comparisons of loads, with the conditional lemma above supplying the responses.

With **two distinct owners**, apply the [two-owner comparison](singular-two-owners.md). In that proof let $P$ be all players other than the two owners, and $T_j$ their total weight on $j$. A viable seat for an owner means its weight divided by $T_j$ tends to infinity, along a subsequence with all ratios convergent in the extended half-line. For every placement of the owners at distinct viable seats, fill the remaining site with its highest-ranked member of $P$. That player's share there tends to one and both entries at the pinned sites tend to zero. The remaining members of $P$ are below all three pinned players. The conditional lemma now gives an actual equilibrium of $P$ at each such placement. Everything else in the cited proof is a comparison on these placements. The unpinned site's load is asymptotic to $T_j$ (every member absent there has relative weight tending to zero), an occupant of a vacated viable site remains there when the other loads change by bounded factors as specified there, and maximizing the second owner's realized payoff then the first owner's gives $M_h$. Failure requires $M_g>M_h$ from the reverse construction, whose own failure would give $M_h>M_g$. All these arguments use only the finiteness of $P$, and hold with the same formulas. If the last site has no remaining player the already known $n\le2$ case applies.

With **one owner** $h$, apply the [single-owner comparison](singular-one-owner.md). Normalize its weights to one, and choose $D$ by the displayed $F_j,v_j$ there, allowing all $n-1$ other players in $F_j$. The two remaining sites B,C each have a unique largest player after excluding $h$. When their maxima differ, pin each maximum on its respective site. Both leaders reject all other sites, which have a larger occupant in the entry column, and the conditional lemma supplies the other players. Now B,C have actual loads asymptotic to their entire non-$h$ column totals. The $F_B,F_C$ comparisons establish stability of $h$. When both maxima are the same player $g$, fix its site $J$ by the displayed $G_j,v_j^g$ of the cited proof. Pin the largest remaining player on the last site $E$. That player obtains a share tending to one and its offers at $D,J$ tend to zero. The conditional lemma supplies an equilibrium for the rest. The proof's inequalities for $F_D,F_J,F_E,G_J,G_E$ now apply verbatim with $U_k$ summing weights of all $n-2$ agents other than $h,g$. They bound each possible follower separately and use only a finite sum. They protect $g$, then $h$. This covers the last possibility and contradicts the assumed failing sequence.

This shows uniformity for the indicated growing prize range. The selected equilibrium can change with the prizes. The proof does not cover arbitrary positive matrices at a prescribed finite scale, or arbitrary larger prize spreads on these same rays.
