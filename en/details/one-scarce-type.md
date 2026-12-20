[Русский](../../ru/details/one-scarce-type.md) / [English](../../en/details/one-scarce-type.md)

# One type of arbitrary size among large populations

Section S4 of the [additional results](../Sukhorukov-Notes.pdf#page=13). The threshold denoted there by $K$ is written here as $M(w,s)$.

## Result

Fix a finite positive matrix of player types and any finite number of common resources, in the original full-menu game with zero backgrounds. Designate one type $s$. There exists a finite threshold $M(w,s)$ such that all positive prize vectors admit a weak pure equilibrium whenever each type other than $s$ occurs at least $M(w,s)$ times. The count of $s$ is any nonnegative integer. If the only type is $s$, the usual common-weight quadratic potential after column scaling gives existence for every population.

We solve two minimization problems, each coupling the supply of the designated type across all small resources.

## Limiting game and single scarce inventory

If the threshold failed, choose a sequence without equilibria in which every nondesignated count tends to infinity. Pass to a subsequence on which the designated count tends to infinity or is a fixed integer $m\ge0$. In the former case add a dummy type with an arbitrary positive weight row and no players. Now call that type $s$ and put $m=0$. The game is unchanged. In either case the count of $s$ is fixed, and all other type counts tend to infinity. Write $n$ for total population. Normalize prizes to sum to one, and take extended limits $n r_k\to\beta_k$. Large sites $j\in J$ have infinite limit, and small sites $k\in K$ finite limit. There is at least one large site. Small sites with $\beta_k=0$ will be kept empty.

After passing to a subsequence we obtain positive parameters $p_j>0$, type values $d_t>0$, and nonempty sets $E_t=\{j\in J:w_{tj}=d_t p_j\}$ covering all large sites. To see this, assign all players fractionally to the large sites alone. For type counts $n_t$, choose $x_{tj}\ge0$ with $\sum_{j\in J}x_{tj}=n_t/n$ to maximize $\sum_{j\in J}r_j\log\ell_{j,n}$, where $\ell_{j,n}=\sum_t w_{tj}x_{tj}$ is the fractional load per player. The feasible region is compact, a uniform split gives positive loads, and the objective tends to minus infinity as any load approaches zero. Hence the maximum is attained at positive loads. Put $p_{j,n}=\ell_{j,n}/r_j$ and $d_{t,n}=\max_{j\in J}w_{tj}/p_{j,n}$. Moving a small fraction within a type shows that positive assignments occur only on maximizing edges. Then $\sum_t (n_t/n)d_{t,n}=\sum_{j\in J}r_j\to1$. Positivity and finiteness of the matrix bound $d_{t,n}$ above and below uniformly, since the ratio of the maximum to the minimum is bounded by the ratio of the largest to the smallest weight. The equations at positive cells likewise bound $p_{j,n}$ above and below. Extract simultaneous limits $p_j,d_t$. Eventually every positive fractional cell belongs to $E_t$. Types with zero count are assigned $d_{t,n}$ by the same maximum formula.

Represent a player of type $t$ who has not been assigned to a small site by a reservoir with limiting payoff $d_t$. On every positive-limit small site set

$$
B_k=\frac{w_{sk}}{d_s},\qquad b_{tk}=w_{tk},\qquad
L_k(y)=\sum_t b_{tk}y_{tk},\qquad
H_k(y)=\tfrac12\left(L_k(y)^2+\sum_t b_{tk}^2y_{tk}\right).
$$

The small-site stocks $y_{tk}$ are nonnegative integers. For $t\ne s$ allow unlimited supply, and require $\sum_k y_{sk}\le m$. Set all counts to zero at zero-limit sites. On this domain minimize

$$
\mathcal F(y)=
\sum_{k:\beta_k>0,\ k\in K}
\left[\frac{H_k(y)}{\beta_k B_k^2}
-\sum_{t\ne s}\frac{b_{tk}^2}{B_k^2d_t}y_{tk}\right]
+d_s\left(m-\sum_{k\in K}y_{sk}\right).
\tag{1}
$$

The set of minimizers is finite and nonempty. The quadratic growth in physical loads dominates the linear terms since there are finitely many sites and positive weights. With no positive-limit small site there is just one stock array.

For an insertion or removal, let $L$ be the load at the endpoint containing that copy. Its limiting payoff is $v=\beta_k b_{tk}/L>0$. The positive marginal of $H_k$ on insertion (the amount subtracted on removal) is $b_{tk}L$. For an abundant type the corresponding signed addition marginal to the small-site summand of (1) is

$$
\frac{b_{tk}^2}{B_k^2}(1/v-1/d_t). \tag{2}
$$

For the scarce type the small-site addition marginal is exactly $d_s^2/v$, by the definition of $B_k$. Its reservoir cost per copy is $d_s=d_s^2/d_s$.

Consequently at each minimizing array every abundant small-site incumbent receives at least $d_t$ and all abundant small-site entrants receive at most $d_t$, by comparison with unrestricted removal and insertion. A neutral such insertion or removal preserves (1). Thus all abundant limiting moves between reservoirs and small sites or directly between small sites are weakly unprofitable, and a neutral move preserves (1), since it uses only zero marginals from (2). For a scarce copy every available comparison between reservoir and small site, or between two small sites, has exact objective change $d_s^2(1/v_{\rm after}-1/v_{\rm before})$. A scarce reservoir-to-site move requires an unused scarce copy. A direct scarce site-to-site move requires no unused copy. Both are treated on their actual feasible domains. Thus these moves are weakly unprofitable at a minimizer, and each neutral one keeps the array minimizing. In particular all scarce residents receive at least $d_s$, even if every scarce copy is currently placed on a small site. A site with $\beta_k=0$ offers zero limiting payoff, strictly below every occupied source payoff.

## Selection in the finite physical game

For each sufficiently late game, consider assignments with a small-site array minimizing (1) and all remaining copies of type $t$ placed on $E_t$. This finite set is nonempty. The minima use boundedly many abundant copies, the scarce total is at most $m$, and every $E_t$ is nonempty. Minimize on this set

$$
\begin{aligned}
\Psi={}&\sum_{j\in J}\frac{D_j^2+\sum_{i:s_i=j}d_{t(i)}^2}{2r_j}\\
&+\sum_{k\in K:\beta_k>0}
\left[\frac{H_k(y)}{r_k B_k^2}
+\frac{\beta_k}{r_k}
\sum_{t\ne s}
\frac{d_t^2-b_{tk}^2/B_k^2}{d_t}y_{tk}\right],\\
&\hspace{12mm}D_j=\sum_{i:s_i=j}d_{t(i)}.
\end{aligned} \tag{3}
$$

On a large site $j$ the physical load is $p_jD_j$. Its addition marginal on any allowed edge is $d_t^2/u$, where $u$ is the actual physical payoff at the endpoint including the copy. On a small site the quadratic summand has addition marginal $(b_{tk}^2/B_k^2)/u$, since $u=r_kb_{tk}/L$. This is exactly $d_s^2/u$ for **every** scarce addition and removal. For an abundant limiting-neutral addition or removal, $v=d_t$ entails $u=r_k d_t/\beta_k$. Its linear correction in (3) makes the total addition marginal exactly $d_t^2/u$ as well.

In particular a minimizer is stable for every large-to-large move along permitted edges, with no restriction arising from small-site stocks. Its scaled large-site loads converge as

$$
z_j=\frac{D_j}{nr_j}\longrightarrow 1 \quad(j\in J).
$$

For completeness thin the initial fractional rows proportionally by the actual number of small-site residents of each type, leaving the residual large-site row totals. The removed physical mass is bounded. The fractional target satisfies $z^F_j\to1$ since its unthinned value equals $p_{j,n}/p_j$ eventually and $nr_j\to\infty$. Draw an arc from $j$ to $h\in E_t$ for each type-$t$ resident of $j$. Stability on allowed large edges gives $z_j\le z_h+d_t/(nr_h)$ along each nontrivial arc. For the set of sites reachable from $j$, distribute every current large-site copy according to its thinned fractional row proportions. No fractional mass belonging to a resident of this set leaves it. Hence its total actual $d_t$-mass is at most its fractional target mass. Some site in the set has $z_h\le z^F_h$. On the set of predecessors the reversed inequality follows because no flow enters from outside, giving a predecessor with $z_h\ge z^F_h$. Each connecting simple path has at most $|J|-1$ arcs, each error tending uniformly to zero. This gives the desired limit, also when an individual $r_j$ tends to zero. Thus on a large site a current allowed resident's $n$-scaled payoff tends to $d_t$, and the entry offer at any large site $j$ tends to $w_{tj}/p_j$, attaining $d_t$ exactly on $E_t$.

If a chosen minimizer had a strict improvement in infinitely many games, fix its type, endpoints and small stocks on a subsequence. At a small endpoint the scaled payoffs tend to the entry or resident payoffs of (1). At every source the limit is at least $d_t$. At a nonallowed large destination or a zero-limit site one therefore loses strictly in the limit. For allowed endpoints, the limiting move is feasible in the reservoir interpretation and was proved weakly unprofitable. Only a neutral move can thus be profitable along the subsequence. Such a move preserves the minimizing array in (1), including a direct scarce move with both payoffs strictly above $d_s$. The deviation is feasible for (3). At both of its endpoints the addition/removal marginal is exactly $d_t^2/u$. The strict improvement decreases (3), contrary to its minimization. The finite games eventually have full equilibria, a contradiction. This proves the threshold assertion.

The scarcity restriction applies only to the type counts, and neither the type proportions nor the rates at which normalized prizes vanish are bounded. The argument does not cover several independent scarce rows on the positive-limit small resources.
