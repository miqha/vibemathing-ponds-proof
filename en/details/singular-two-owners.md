[Русский](../../ru/details/singular-two-owners.md) · [Separated weights](separated.md)

# Two players account for the three column maxima

Consider the sequence of games in [the separated-weight argument](separated.md) in which the three rewards approach a common limit $R>0$ and exactly two players, $h,g$, attain the three column maxima. There are a fixed number $n\ge3$ of players, full menus and no background loads. Before normalization, $w_{ij}=c_{ij}t^{a_{ij}}$ with fixed $c_{ij}>0$ and distinct exponents in each column. As $t\to\infty$, the ratio of any lower weight to any higher one in the same column tends to zero. We show that all sufficiently late games have a pure Nash equilibrium.

Suppose otherwise and pass to a sequence of games without an equilibrium. Normalize each column to sum to one. This preserves payoffs. Let $P$ denote the players other than $h,g$, and put $T_j=\sum_{p\in P}w_{pj}$. Each $T_j$ is positive and tends to zero. We can pass to a subsequence on which the locations of the column maxima are fixed and all six ratios $w_{ij}/T_j$ for $i\in\{h,g\}$ have limits in the extended nonnegative half-line.

Call a resource $j$ **primary** for $i$ if the weight $w_{ij}$ has a positive limit. Call it **viable** for $i$ if $w_{ij}/T_j\to\infty$. Each of the two players has at least one primary resource, and each resource is primary for one of them. Every primary resource is viable. On a nonviable resource the ratio remains bounded.

## Conditional responses

Fix $h,g$ on distinct resources viable for them. On the third resource $j$ fix the heaviest member of $P$ in that column. Everyone still free weighs less than the corresponding fixed player on every resource. Apply the conditional equilibrium lemma of [the separated-weight argument](separated.md). The player fixed on $j$ receives a share tending to one, and either deviation yields a share tending to zero by viability. We therefore have an equilibrium of $P$ given the positions of $h,g$. If $P$ contains at most four players, one can also apply [Proposition 3 of the preprint](../Sukhorukov-Preprint.pdf#page=3) directly to the background loads from $h,g$. Choose one such response for every placement on a common subsequence. There are only finitely many placements.

Let $L_j$ be the load on the resource $j$ occupied by neither of the two distinguished players. For any conditional response we have

$$
\frac{L_j}{T_j}\longrightarrow1.
\tag{1}
$$

Indeed, a player $p\in P$ on another resource $k$ receives at most $r_kT_k/w_{ik}$, where $i$ is the distinguished player there. This tends to zero. Moving to $j$ guarantees at least $r_jw_{pj}/T_j$. Thus the weights in column $j$ of members of $P$ absent from that resource sum to $o(T_j)$.

## Who stays when a resource is vacated

Compare two placements of the distinguished players and their chosen conditional responses. Write $Q_k$ for the load from $h,g$ alone on resource $k$. Suppose one of them occupies $j$ in placement I and neither does in placement II. If

$$
\frac{Q_k^{\mathrm{I}}+T_k}{Q_k^{\mathrm{II}}}=O(1)
\qquad(k\ne j),
\tag{2}
$$

then eventually every member of $P$ occupying $j$ in I also occupies it in II.

Indeed, let $p$ be such a player in I, with payoff $u$. Stability gives

$$
\frac{r_k w_{pk}}{Q_k^{\mathrm{I}}+T_k}
\le u\le\frac{r_j w_{pj}}{Q_j^{\mathrm{I}}}
\qquad(k\ne j).
$$

On either alternative $k$ in II the payoff is at most $r_kw_{pk}/Q_k^{\mathrm{II}}=O(u)$ by (2). On $j$ in II the guaranteed payoff $r_jw_{pj}/T_j$ exceeds $u$ by a factor tending to infinity because $Q_j^{\mathrm{I}}/T_j\to\infty$. Thus $p$ must occupy $j$ in II. This comparison works for arbitrary choices of conditional equilibria.

## Choosing the first player’s resource

Let $D_h$ denote the nonempty set of primary resources of $h$. Each $j$ in this set leaves a different viable resource for $g$. Indeed, a primary resource of $g$ is viable, and the separated weights give a unique maximum in each column.

For each $j\in D_h$ place $h$ on $j$. Among the placements of $g$ on a different viable resource, with the conditional responses already chosen, select one maximizing the realized payoff to $g$. We verify that $g$ is stable.

- The current share of $g$ tends to one. On $j$ the weight of $h$ has positive limit, so the share upon entry stays bounded away from one.

- If the remaining resource $k$ is nonviable for $g$, then $w_{gk}/T_k$ is bounded. By (1) the share upon entry again stays bounded away from one.

- If $k$ is viable, compare I with $g$ on $k$ to the selected placement II. At $j$ the weight of $h$ is fixed. On the other resource the former distinguished load was zero and the new load is the viable weight of $g$. Thus (2) holds. Every member of $P$ on $k$ in I is there in II. The payoff to $g$ in I is therefore at least the payoff from moving to $k$ in II, and by selection cannot exceed the current payoff in II.

Among the selected placements, choose one maximizing the realized payoff of $h$. Call this payoff $M_h$. All other players are stable. We now check the primary alternatives of $h$.

For another $k\in D_h$ compare the selected placement I with $h$ on $k$ to the final placement II. If $g$ occupies $k$ in II, its weight eventually exceeds $T_k$. Thus moving there gives $h$ at most the payoff in I.

Otherwise neither distinguished player occupies $k$ in II. On the resource of $g$ in I, either $g$ remains in II or $h$ replaces it. In the first case viability gives (2). In the second the new weight has positive limit since the resource is primary for $h$, whereas all weights in I are at most one. On the third resource the former distinguished load was zero and the new one is a viable weight. Hence (2) applies, so every member of $P$ on $k$ in I remains there in II. Again moving there gives $h$ at most the payoff in I. Both bounds are at most $M_h$.

## Comparing the two orders

Repeat the construction starting with $g$, obtaining a payoff $M_g$ at a candidate where all other players are stable and $g$ rejects all primary alternatives.

If the candidate starting with $h$ fails, the only possible strict improvement is a move by $h$ to a nonprimary resource $k$. That resource is primary for $g$. If $g$ were there, the entering share of $h$ would tend to zero. Hence neither is there. By (1),

$$
\frac{L_k}{T_k}\longrightarrow1,\qquad
\frac{w_{hk}}{w_{gk}}\longrightarrow0.
$$

Eventually $L_kw_{gk}>T_kw_{hk}$, so

$$
\frac{r_kw_{gk}}{w_{gk}+T_k}
>
\frac{r_kw_{hk}}{w_{hk}+L_k}
>M_h.
$$

The resource $k$ belongs to $D_g$, since $h$ has a primary resource different from $k$. The left side is a lower bound on the realized payoff to $g$ when assigned there. Thus failure of the first candidate implies $M_g>M_h$. By symmetry failure of the second implies $M_h>M_g$. Both cannot fail. Since only finitely many comparisons are needed, they hold simultaneously from some index onward. This contradicts the assumed sequence without equilibria.
