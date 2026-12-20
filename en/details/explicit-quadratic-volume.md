[Русский](../../ru/details/explicit-quadratic-volume.md) / [English](../../en/details/explicit-quadratic-volume.md)

# An explicit quadratic bound for log-weight boxes

Proof of the estimate in Section S6.2 of the [additional results](../Sukhorukov-Notes.pdf#page=21). Here $m$ counts pairs of weights in a column, with repetition, so $m^3$ is the quantity denoted there by $M$.

Let $n\ge2,\ m=n(n+1)/2,\ N=\binom{m^3}{2}$, and use natural logarithms. Put $B=3\log n$ and $A=6\log n+\log(4n^3)+2$. For any Cartesian product of $3n$ log-weight coordinate intervals of common length $L>0$, the fraction of that box occupied by matrices for which *some* positive rewards give a game without a weak pure equilibrium is at most

$$
\min\!\left(1,\frac{4N^2(AB+1)}{L^2}\right). \tag{1}
$$

The bound does not depend on the center. For $n=1$ failure is impossible. The proof also gives a deterministic second-product condition for each matrix off a finite union of exact equalities.

Let $\mathcal M$ be the $m^3$ formal weight monomials consisting of two factors from each of the three resource columns, allowing repeated factors. Let $D$ consist of all nonzero unoriented exponent differences between these monomials, with either representative sign fixed once. Thus $|D|\le N$ and each entry of each $d\in D$ has absolute value at most two. A difference within a simple resource-cycle polynomial belongs to this family up to sign. For a two-site cycle multiply both terms by the same squared weight in the unused column. Denote by $x=\log W$ a failing point. The [finite resource-cycle comparison](all-prizes.md) supplies $h\in D$ with $|h\cdot x|\le B$. Take a primitive normal $\ell$ proportional to $h$, set $u=\ell\cdot x$, and first suppose $u\ne0$.

**Second comparison.** Some $d\in D$ independent of $\ell$ satisfies

$$
|d\cdot x|\le R(u):= A+\log^+(1/|u|),
\qquad \log^+(v)=\max(0,\log v).
$$

Otherwise choose a coordinate $p$ with $|\ell_p|\ge1$. Change $x_p$ by $-u/\ell_p$ to reach $\ell^\perp$. This changes every $d\cdot x$ by at most $2B$, because $0<|u|\le B$. All signs of comparisons for $d$ independent of $\ell$ therefore persist there. Choose $a\in\ell^\perp$ sufficiently close to the projected vector to preserve those finitely many signs and to have full integral kernel exactly $\mathbb Z\ell$. Such points form the complement in this hyperplane of countably many proper hyperplanes.

Group the surviving monomials of any nonzero cleared simple-cycle polynomial into layers of equal $a$-order. Every physical term in a layer below the highest layer is smaller by a factor at least $e^{R(u)}$ than every top term, because their signed difference is independent of $\ell$ and its comparison sign was preserved. If the highest layer contains both signs, it consists of one positive and one negative term, as proved below.

Let $M_0$ be the largest physical value of a top term. With a single sign at the top its signed sum has absolute value at least $M_0$. For opposite signs, the ratio of the two monomials equals $\exp(ku)$ with nonzero integer $k$, so the absolute top sum is at least $M_0(1-e^{-|u|})$. The latter is at least $\tfrac12 M_0\min(1,|u|)$. The total magnitude of all lower terms is at most $2n^3e^{-R(u)}M_0$, strictly below this last bound by the choice of $A$. Consequently every such polynomial has the sign of its physically largest top term, allowing any representative if multiple terms of the same sign share the maximum.

Perturb $a$ to a jointly rationally independent vector $a'$, preserving the strict layer orders and with $\ell\cdot a'$ having the sign of $u$. In each top layer the extremal monomial at $a'$ agrees with the physical order, since every vector difference in that layer is a multiple of $\ell$. The exact ray with direction $a'$ thus has, eventually, exactly the physical signs of every cycle polynomial under consideration. Identically zero polynomials vanish in both games. A failing matrix admits a choice of one strict improvement at every profile, for which all simple resource-cycle signs are negative. The ray would retain these signs, so the resource-cycle criterion would give failing prizes there. This contradicts the [generic all-prize theorem](all-prizes.md), and proves the second comparison.

**Integration.** The sets $h\cdot x=0$ have measure zero in the full-dimensional box. Every remaining failing $x$ therefore satisfies $0<|u|\le B$ and $|d\cdot x|\le R(u)$ for some one of at most $N^2$ pairs $(\ell,d)$. These two integer forms are independent. There are two coordinates in which their $2$-by-$2$ coefficient minor has absolute determinant at least one. With all other coordinates fixed, the preimage of this region under the induced affine map has area bounded by

$$
\int_{-B}^B 2\bigl(A+\log^+(1/|u|)\bigr)\,du
\ \le\ 4(AB+1),
$$

since $\int_0^1\log(1/u)\,du=1$. Intersecting with the chosen coordinate square of side $L$ gives conditional probability at most $4(AB+1)/L^2$. Sum over the pairs to obtain (1). There is no assumption of independence between the two tested monomial ratios, and the event quantifies over all positive prizes simultaneously.

## Leading terms under one integer relation

Here is the argument used in the second comparison. The order of a monomial of exponent vector $p$ is $p\cdot a$. On each side of a cleared simple-cycle polynomial the factors at a visited resource are a fixed weight times a sum of distinct weights. The monomial support of each side is a Cartesian product over the visited columns. Within a side, every monomial occurs once. Canceling common monomials therefore leaves coefficients of absolute value one. Because the integer relation lattice of $a$ is $\mathbb Z\ell$, exponent vectors in a single layer lie on a line parallel to $\ell$.

**Distinct exponents within each column.** Each side has a unique largest monomial before cancellation, since the largest term in each local sum is unique. If the original highest order survives, each sign contributes at most one term of that order. Otherwise the unique largest monomial is the same on both sides. Let its exponent vector be $p_0$. A term survives on a given side precisely when at least one of its local factors lies outside the intersection of the two local supports. Each highest surviving term differs from $p_0$ in exactly one column. Indeed, retain a single factor outside that intersection and restore every other factor to its unique maximum. This strictly increases the order if any other factor changes and still leaves a surviving term. For each fixed exceptional column a given side thus has at most one maximum.

If two maximizing vectors differ from $p_0$ in different columns, every other point on the line through them differs from $p_0$ in both columns, so it cannot be another maximum. If all maximizing vectors differ from $p_0$ only in a single common column, there is at most one per sign by the same uniqueness argument.

**Equal exponents within a column.** The difference of the corresponding coordinate vectors generates the only integer relation up to sign. In a layer, all multiplicities outside those two weights are fixed. Since a visited column contributes two factors, three distinct monomials could occur only with local factors $x_1^2,x_1x_2,x_2^2$. The extreme terms must be on opposite sides, since the single fixed variable in that column is different for each extreme. The incoming player's weight is included in the load upon entry, and the departing player's weight in the load before departure. Thus each side's sum contains the other side's fixed weight. Both sides therefore contain the factor $x_1x_2$ with the same factors on the other resources. The middle term cancels, excluding a third surviving monomial.

In either case, if both signs occur in the highest surviving layer, exactly one term of each sign occurs.
