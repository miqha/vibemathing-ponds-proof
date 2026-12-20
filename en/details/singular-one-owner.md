[Русский](../../ru/details/singular-one-owner.md) · [Separated weights](separated.md)

# One player has the largest weight on all three resources

This is the case in which all three rewards approach a common positive limit $R$ and one player $h$ has the largest weight in each column. We consider the sequence of games in the separated-weight argument, with a fixed number $n\ge3$ of players, full menus and no background loads. Before normalization, $w_{ij}=c_{ij}t^{a_{ij}}$ with fixed $c_{ij}>0$ and distinct exponents in each column. As $t\to\infty$, the ratio of any lower weight to any higher one in the same column tends to zero. We show that all sufficiently late games in the sequence have a pure Nash equilibrium.

We use the conditional equilibrium lemma from [the separated-weight argument](separated.md). Once a leader is fixed on each resource and every free player weighs less than its leader on each resource, the free players admit a simultaneous equilibrium for sufficiently late games. With at most four free players this also follows from [Proposition 3 of the preprint](../Sukhorukov-Preprint.pdf#page=3), treating the fixed weights as background loads. All choices of leaders are drawn from a finite set. If needed, start with a sequence of failures and pass to a common subsequence for these conditional equilibria.

## Choosing a resource for the first player

Divide each column by the corresponding weight of $h$. This preserves payoffs and gives $w_{hj}=1$ for every $j$. Denote the other players by $I$ and put $T_j=\sum_{i\in I}w_{ij}$. Thus $T_j\to0$. For each resource $j$ define

$$
F_j=\left\{i\in I\ \middle|\
\frac{r_k w_{ik}}{T_k}\le\frac{r_j w_{ij}}{1+w_{ij}}
\quad(k\ne j)\right\},
\qquad
v_j=\frac{r_j}{1+\sum_{i\in F_j}w_{ij}}.
$$

Suppose $h$ is on $j$ and all other players are stable. Every player sharing $j$ with $h$ belongs to $F_j$. Indeed, the right side bounds the current payoff from above. The left side is guaranteed upon moving to $k$, even if all of $I$ are then on that resource. The denominator includes the entrant. Hence the payoff to $h$ is at least $v_j$. Since reward ratios are bounded, we also have

$$
i\in F_j\quad\Longrightarrow\quad
\frac{w_{ik}}{T_k}=O(w_{ij})\quad(k\ne j).
\tag{1}
$$

Place $h$ on a resource $D$ maximizing $v_j$. Call the other two resources $B,C$. All estimates below are uniform over the finitely many choices of players and resources.

## Different leaders on the two remaining resources

Suppose the players of largest weight in $I$ on $B,C$ are distinct. Fix each on the respective resource. Every other player is lighter than the fixed leader in each column, so the conditional lemma applies. Each of the two new leaders receives a share tending to one. Either deviation would meet a heavier player on the destination resource, giving a share tending to zero. Thus both leaders are stable. The loads on $B,C$ are asymptotic to $T_B,T_C$, respectively.

Every $i\in F_B$ must occupy $B$. Indeed, on $C$ the payoff would be at most $O(w_{iC}/T_C)=O(w_{iB})$ by (1). On $D$ it would be at most $r_Dw_{iD}=O(T_Dw_{iB})$. But $B$ guarantees $r_Bw_{iB}/T_B$, eventually strictly larger than either bound because $T_B\to0$. Likewise all members of $F_C$ occupy $C$. Thus the payoffs to $h$ from moving to the two alternatives are at most $v_B,v_C$, whereas the current payoff is at least $v_D$. This proves stability of all players.

## The same player leads on both remaining resources

Suppose $g\in I$ is the heaviest remaining player on both $B$ and $C$. Write $I'=I\setminus\{g\}$, $b_j=w_{gj}$ and $U_j=\sum_{i\in I'}w_{ij}$ for each resource. Then $U_B/b_B,U_C/b_C\to0$. Eventually $g$ belongs to neither $F_B$ nor $F_C$. Otherwise (1) would force its normalized weight on the other remaining resource to tend to zero, whereas that weight tends to one.

For $j\in\{B,C\}$ let $k$ be the other resource of the pair. Define

$$
G_j=\left\{i\in I'\ \middle|\
\max\left\{\frac{r_k w_{ik}}{U_k},\frac{r_D w_{iD}}{1+U_D}\right\}
\le\frac{r_j w_{ij}}{b_j+w_{ij}}\right\},
\qquad
v_j^g=\frac{r_j b_j}{b_j+\sum_{i\in G_j}w_{ij}}.
$$

With $h$ on $D$ and $g$ on $j$, any stable player sharing the latter resource with $g$ must belong to $G_j$. Both alternative payoffs on the left are guaranteed even under the largest possible load from $I'$. Place $g$ on the resource $J$ maximizing $v_j^g$ over the pair, and let $E$ be the remaining resource.

Fix the heaviest player of $I'$ on $E$ and use the conditional lemma for everyone still free. The player fixed on $E$ receives a share tending to one, and either deviation yields a share tending to zero. Hence the players of $I'$ are stable.

**Stability of the second leader.** Every $i\in G_E$ must be on $E$. The defining inequalities give

$$
\frac{w_{iJ}}{U_J}=O(w_{iE}/b_E),\qquad
\frac{w_{iD}}{1+U_D}=O(w_{iE}/b_E).
$$

On $D$ the payoff is at most $r_Dw_{iD}=O(w_{iE}/b_E)$ because $U_D\to0$. On $J$ it is at most $r_Jw_{iJ}/b_J=O((U_J/b_J)w_{iE}/b_E)$. On $E$ the guaranteed payoff $r_Ew_{iE}/U_E$ eventually exceeds both bounds since $U_E/b_E\to0$. This forces the claimed placement.

Thus moving to $E$ gives $g$ at most $v_E^g$. All players sharing $J$ with $g$ belong to $G_J$, so the current payoff is at least $v_J^g\ge v_E^g$. This lower bound tends to $R$ because $U_J/b_J\to0$, whereas moving to $D$ gives at most $r_Db_D\to0$. Hence $g$ is stable.

**Stability of the first leader.** The load on $J$ includes $b_J$, eventually greater than $U_J$. Since $F_J\subseteq I'$, moving there gives $h$ at most $v_J$. Every $i\in F_E$ must be on $E$. On $J$ the payoff would be at most $r_Jw_{iJ}/b_J=O(w_{iE})$ by (1) and $b_J/T_J\to1$. On $D$ it would be at most $r_Dw_{iD}=O(T_Dw_{iE})$. The guaranteed payoff $r_Ew_{iE}/T_E$ on $E$ eventually exceeds both bounds. Thus moving there gives $h$ at most $v_E$.

All players sharing $D$ with $h$ are now stable, so they belong to $F_D$. The payoff to $h$ is at least $v_D\ge\max(v_J,v_E)$. This proves the last required comparison.
