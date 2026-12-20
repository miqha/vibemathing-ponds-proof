[Русский](../../ru/details/two_populations.md) / [English](../../en/details/two_populations.md)

# Pure equilibrium for two arbitrary populations on common resources

Proof of the result for two types in Section S4 of the [additional results](../Sukhorukov-Notes.pdf#page=13).

Let $d\ge1$ be finite. Every player may choose any of the $d$ resources, with positive prizes $r_j$. There are $n$ copies of one positive weight row and $m$ copies of a second positive row. Optional fixed nonnegative physical backgrounds are permitted. The payoff on a site is its prize times the player's weight divided by its full occupied load, including that player. **For every such pair of rows and every two nonnegative integer population sizes there is a weak pure equilibrium.** This includes games on three resources, but it makes no assertion about three or more different player rows.

Divide each column, including its fixed background, by its first-type weight. The two types, called $A,B$, have weights $1,h_j$ at site $j$, where $h_j>0$ is arbitrary. Denote the normalized background by $D_j$. Cost is the reciprocal of payoff. If one population is absent, filling the cheapest reciprocal slots of the other gives an equilibrium. Below assume $n,m\ge1$.

## 1. Slots with threshold at least one

First fix the number $m$ of type $B$ and vary the number of type $A$. At a parameter $p>0$, give the $s$-th slot for type $B$ at site $j$ the score

$$
u_j(s;p)=\min\{h_j,\, p r_j/(s+D_j/h_j)\},\quad s=1,2,\ldots .
$$

Take $m$ highest-scoring slots, using a prefix at each site. Write $l_j$ for the selected count there and $q$ for the lowest selected score. Every used site's last slot has score at least $q$, and every unselected next slot has score at most $q$. We work wherever $q\ge1$. For this assignment of $B$, put

$$
K_j=K_j(l,p)=\max(0,\lfloor p r_j-D_j-h_j l_j\rfloor).
$$

Place the $A$ players in all slots of reciprocal cost strictly below $p$ and any subset of the final slots of cost exactly $p$. Here the $a$-th $A$-slot costs $(D_j+h_j l_j+a)/r_j$. The largest allowed count at $j$ is $K_j$. Unit-player incumbents then cost at most $p$ and all their entrances cost at least $p$. The actual physical load $X_j$ satisfies

$$
D_j+h_j l_j\le X_j\le\max(D_j+h_j l_j,p r_j),\qquad X_j\ge p r_j-1. \tag{1}
$$

All $B$ incumbents have reciprocal cost at most $p/q$. Indeed at an occupied site $h_j\ge q$ and $D_j+h_j l_j\le p h_j r_j/q$ by its selected score. For an entrance to a site with $h_j>q$, its unselected next score is at most $q$, so the linear term in that score is at most $q$. Thus $D_j+h_j(l_j+1)\ge p h_j r_j/q$, protecting that entrance even without $A$ residents. For $h_j\le q$ the entrant alone suffices if $p r_j\le q$. Otherwise (1) yields

$$
X_j+h_j\ge p r_j-1+h_j\ge (p r_j/q)h_j,
$$

since $(p r_j-q)(1-h_j/q)+q-1\ge0$. Thus these are full equilibria, including optional boundary slots and sites with $h_j<1$.

## 2. Crossing an exchange of two equally ranked slots

Fix $p$ and two optimal prefix assignments $l,l'$ differing by a $B$ transfer $i\to j$, with removed and added slots both of cutoff score $q\ge1$. Write $K,K'$ for their full unit counts from §1, and $n_0=\sum_s K_s$, $n_1=\sum_s K'_s$. We claim every integer $n_0<n\le n_1$ has a full equilibrium.

With $l'$ chosen, place the $n$ unit players in their cheapest slots, giving counts $k_s$. This protects all $A$ players. Since $n\le n_1$, $k_s\le K'_s$ at every site, so every unit incumbent costs at most $p$ and every $B$ incumbent at most $p/q$ by the upper bound in (1). All sites except $i$ have $k_s\le K'_s\le K_s$. We have $k_i\ge K_i+1$ and

$$
\sum_{s\ne i}(K_s-k_s)=(k_i-K_i)-(n-n_0). \tag{2}
$$

The source increment $K'_i-K_i$ is at most $\lceil q\rceil$. If $h_i=q$ this follows by removing weight $q$ in the clipped floor. If $h_i>q$, its old slot's linear term is exactly $q$, so $p r_i=q(l_i+D_i/h_i)$ and $K_i=0$. After removal the unclipped available capacity is $h_i-(h_i-q)(l_i+D_i/h_i)\le q$, since $l_i\ge1$. This gives the stronger bound $K'_i-K_i\le q$ in the latter case.

For all $s$ with $h_s>q$ the next-slot bound protects $B$ entry as in §1. At the source when $h_i=q$, its entry load is $D_i+h_i l_i+k_i\ge p r_i$ by $k_i\ge K_i+1$ and (1) at the old assignment. For any other site with $h_s\le q$, put $b_s=K_s-k_s\ge0$. If $b_s\le q-1$, then since $l'_s\ge l_s$ the entry load is at least $p r_s-1-b_s+h_s\ge p r_s+h_s-q$. For $p r_s\ge q$ this is at least $(p r_s/q)h_s$ by $(p r_s-q)(1-h_s/q)\ge0$. For $p r_s<q$ the entrant's own weight already suffices.

If all entries are protected at cost $p/q$, the claim follows. Otherwise let $s$ have a $B$ entry with cost strictly below $p/q$. It follows that $s\ne i$, $h_s\le q$, and $b_s>q-1$. By (2), the total loss is at most $\lceil q\rceil-1$. For integral $q$ this is impossible. For nonintegral $q=H+f$, $H=\lfloor q\rfloor\ge1$ and $0<f<1$, equality throughout forces

$$
n=n_0+1,\qquad k_i=K'_i=K_i+H+1,\qquad b_s=H,
\qquad k_t=K_t\ \ (t\ne i,s). \tag{3}
$$

In particular there is only one potentially underprotected destination. It cannot be $j$. Otherwise $q\le h_j$ by the added slot and $h_j\le q$ by the failure, giving $h_j=q$. Its post-entry load includes two more $B$ weights than in the old assignment. By (1) this is at least $p r_j-1-H+2q\ge p r_j$, contrary to failure. Hence $s,i,j$ are distinct.

Redirect the $B$ just added at $j$ to $s$, keeping all unit players fixed. Since $k_j=K_j$ by (3) and $k_j\le K'_j\le K_j$, the old and new unit capacities agree at $j$. The addition of $h_j\ge q\ge1$ reduces every positive old capacity by at least one, so in fact $K_j=K'_j=k_j=0$. The old next unit slot there costs strictly more than $p$. In particular $D_j+h_j(l_j+1)\ge D_j+h_jl_j+1>p r_j$. The added slot of score $q$ was therefore on its linear part, and after redirection a $B$ entrance to $j$ costs exactly $p/q$.

The new $B$ incumbent cost at $s$ is the formerly underprotected entry, strictly below $p/q$. The **next** $B$ entry there costs at least $p/q$. Indeed let $x=D_s+h_s l_s+k_s\ge0$, the load before redirection. We have $l'_s=l_s$. Since $K_s=k_s+H>0$, the floor at the old assignment gives $p r_s=x+H+\delta$ with $0\le\delta<1$. The physical deficit after adding one $B$ is

$$
(p r_s/q)h_s-(x+h_s)
=(h_s/q)(\delta-f)-(1-h_s/q)x < h_s/q\le h_s.
$$

The full weight of one further entrant covers this deficit. Other $B$-resident costs did not rise except at $s$, where all receive the same protected cost. Other $B$-entry costs are unchanged. This proves $B$ stability.

For $A$, all new incumbent costs are at most $p$. The only increased load is at $s$, where the failed $B$-entry test gives $x+h_s<(p r_s/q)h_s\le p r_s$. Every next unit slot outside $s$ costs strictly above $p$. At $i$ this is $k_i=K'_i$, at $j$ it follows from $K_j=0$ at the restored old $B$ count, and at the other sites it follows from $k_t=K_t$ at unchanged background. An $A$-resident outside $s$ has unchanged incumbent cost and faces a more expensive entry to $s$ than in the preceding cheapest-slot assignment. Thus every original deviation of both populations is protected, proving the exchange claim.

## 3. Which population sizes the sweep supplies

Let $J_B=\{j:h_j\ge1\}$ and suppose this set is nonempty. Define $p_B$ to be the $m$-th smallest cost of a $B$ slot in the absence of the other type, given by $(D_j/h_j+s)/r_j$ on $J_B$. Call these the bare costs. At $p_B$, choose the $m$ cheapest bare slots on $J_B$, using prefixes. This gives an optimal $B$ score selection at cutoff exactly 1. Selected bare costs are at most $p_B$, the $m$-th equals $p_B$, every unselected bare cost on $J_B$ is at least $p_B$, and outside $J_B$ the score cap is less than 1. The next unit slot on $j\in J_B$ has numerator

$$
D_j+h_j l_j+1\ge D_j/h_j+l_j+1\ge p_B r_j.
$$

Therefore the smallest unit total available by §1 at this starting point is

$$
n_{\min}=\#\{(j,s):h_j<1,\ s\ge1,\ (D_j+s)/r_j<p_B\}. \tag{4}
$$

As $p$ increases from $p_B$, the cutoff stays at least 1 since each score is nondecreasing. On a compact interval, with fixed tie-breaking respecting prefixes, only finitely many changes of optimal selections occur. Only the first $m$ slots per site are required and their score functions are linear up to a constant cap. Permanent equalities do not change order. At a change both adjacent selections are optimal at that $p$. The special start selection and the right-hand selection at $p_B$ are optimal there as well. Between any such two optimal prefix allocations one can move one surplus unit at a time to a deficit site. The donor's last and recipient's next slots have the same cutoff score, because only cutoff ties can differ between optimal selections. Thus §2 fills every upward jump in the full unit totals along this chain. At a fixed $B$ allocation, a floor jump is filled by any subset of the unit slots costing precisely $p$, by §1. The full at-most-$p$ total agrees with its right-hand limit, and the strict-below-$p$ total with its left-hand limit. For $p$ sufficiently large the full unit total exceeds any prescribed $n$ regardless of the selection, since $l_j\le m$. Starting with (4), this proves existence for every $n\ge n_{\min}$. Downward jumps cannot skip a prescribed integer on its first upward crossing.

## 4. Swapping the roles

If $J_B$ is empty, interchange the two types and normalize columns again. All new ratios are greater than 1, so (4) is zero in that orientation. If $J_B$ is nonempty but $n<n_{\min}$, let $p_A$ be the $n$-th smallest bare $A$ slot $(D_j+s)/r_j$ on $J_A=\{j:h_j\le1\}$. This is well-defined, and (4) implies $p_A<p_B$ since already more than $n$ such bare slots on the subset $h_j<1$ cost strictly below $p_B$. In the interchanged orientation the background is $D_j/h_j$ and the ratios are $1/h_j$. Its version of (4) counts precisely the bare $B$ slots on $h_j>1$ that cost strictly below $p_A$. Their number is at most the number on $J_B$ strictly below $p_B$, which is less than $m$ by definition of the $m$-th slot. The reversed sweep therefore supplies the desired $m$. Ties at $h_j=1$ are included in either eligible starting set and excluded from both strict complementary counts in (4). The proof now covers all population sizes and positive rows.
