# Temporal aggregation of adversarial portfolio returns

Research checkpoint, 2026-12-02. Shifan Zhang. AI assistance was used for the derivations, examples and local checks. This note extends the plane algorithm in this directory. Its purpose is to record the fully specified reduction, its structural assumption and the cost of imposing it. An independent prior-art audit for this particular use of aggregation is outstanding.

## A block that can be traded

Fix a positive integer $b$. A base portfolio algorithm plays an interior portfolio $w_j$ before block $j$. On **every** round of the block, rebalance to $w_j$, even after the holdings drift. Observe the nonnegative nonzero asset returns $r_{jt}$, then pass the following single return to the base algorithm at the close of the block:

$$
 m_j=\frac1b\sum_{t=1}^b\frac{r_{jt}}{w_j^\top r_{jt}}.
$$

Row rescaling has no effect. Only a running vector sum is required. The base algorithm sees $m_j$ after playing $w_j$, as in the ordinary online protocol.

**Block transfer theorem.** Assume $N$ complete blocks. For every fixed comparator $u$ and every realized path, including adaptive market paths,

$$
 \sum_{j,t}\log\frac{u^\top r_{jt}}{w_j^\top r_{jt}}
 \le b\sum_{j=1}^{N}\log\frac{u^\top m_j}{w_j^\top m_j}.
$$

Indeed $w_j^\top m_j=1$. The $b$ nonnegative relative gains of $u$ have arithmetic mean $u^\top m_j$. AM–GM and multiplication prove the inequality, including zero comparator wealth. The learner achieves equality against itself on one block. This is also the supporting hyperplane inequality for the concave geometric mean of the $b$ linear gains. Jensen's inequality supplies the reduction. The additional observation is that its supporting linear return can have much lower geometric complexity across blocks than the observed returns themselves.

The same argument covers adaptively terminated blocks of lengths $1\le h_j\le b$, including the last incomplete block. Use $m_j=b^{-1}[\sum_{t=1}^{h_j}r_{jt}/(w_j^\top r_{jt})+(b-h_j)\mathbf1]$. The missing relative gains are one. A stopping decision may use observations through the end of the current round. The guarantee concerns the geometry of the padded rows actually supplied to the base algorithm.

When these synthetic rows lie in a union of $K$ planes, the algorithm of `main.tex` gives cumulative regret at most $b[30(d-1)\log(H+16d)+1]$ with $H\ge\max\{d,N,2\}$ a known base horizon. Each original observation costs $O(d)$ work to accumulate. A closing round also takes $\operatorname{poly}(d,K,\log H)$ real operations. Choosing $H=\max\{d,T,2\}$ suffices. For constant $b$ and polynomially bounded $K$, this gives the requested two rates on this pathwise market class. The class depends on the weights actually traded. Its membership is checkable as the synthetic rows arrive, and a predetermined anchor cap provides the previous worst-round-time option on arbitrary markets.

## An observable second-order cost for exogenous block means

Alternatively choose any positive scalar unit for each observed row and write $x_{jt}$ for the rescaled row. The units can be an external convention, such as component-sum normalization. Consider equal block lengths and feed the ordinary mean $s_j=b^{-1}\sum_t x_{jt}$ to the base trader. For positive gains put

$$
 J_j(v)=b\log(v^\top s_j)-\sum_t\log(v^\top x_{jt})\ge0.
$$

The exact block identity is

$$
 \sum_t\log\frac{u^\top x_{jt}}{w_j^\top x_{jt}}=
 b\log\frac{u^\top s_j}{w_j^\top s_j}+J_j(w_j)-J_j(u).
$$

Consequently the block trader on the means pays at most $\sum_j J_j(w_j)$ in addition to $b$ times the base regret. Zero comparator gains cause no problem in the upper bound, as seen by continuity or directly by the wealth inequality. Define $q_{jt}=(w_j^\top x_{jt})/(w_j^\top s_j)>0$. Their block mean is one. Integration of $z/(1+z)$ gives

$$
 J_j(w_j)=\sum_t(q_{jt}-1-\log q_{jt})
 \le\sum_t\frac{(q_{jt}-1)^2}{2\min(1,q_{jt})}.
$$

This certificate depends only on the scalar dispersion experienced by the actual portfolio. Individual coordinates may vary widely within a block. If deviations in the traded gain are bounded by $\epsilon<1$ relative to the block mean, the surcharge is at most $T\epsilon^2/[2(1-\epsilon)]$. Without a restriction on either the block means or their geometric compression cost this theorem has no uniform fast implementation. At constant nonzero scalar dispersion the surcharge may be linear.

## A full-rank family requiring one raw plane per pair

Take $d\ge3$, pair length two and $0<\rho<1$. For each pair choose different unit directions $h_j\in\mathbf1^\perp$ with no two equal up to sign. Use returns $\mathbf1+\rho h_j,\mathbf1-\rho h_j$. Select directions spanning $\mathbf1^\perp$ to give the raw history rank $d$. Every return is strictly positive. All rows lie on the same sphere in the affine hyperplane $\mathbf1^\top r=d$. A two-dimensional linear subspace intersects that hyperplane in at most an affine line, which intersects the sphere in at most two points. Thus the minimum raw plane cover has $N$ planes for $2N$ rows. Its size is attained by grouping antipodes about $\mathbf1$.

Both ordinary pair means and the means in units of uniform wealth equal $\mathbf1$. The variant that plays uniform whenever its signal history consists entirely of constant rows is valid for the plane base learner: the exact regularized optimum on those prefixes is uniform by permutation symmetry and uniqueness. It can directly return that point before numerical optimization. The comparator's pair return is $1-\rho^2(u^\top h_j)^2\le1$; the uniform trader earns one. Regret is exactly zero. This family proves strict separation of the structural assumptions, including a case with a trivial optimum. It is not evidence about returns in empirical markets.

For an exact rational version when $d=3$, take $p=(1,-1,0)$, $q=(1,1,-2)$, and $t_j=j/(3N+1)$ for $1\le j\le N$. Set $h_j=[(1-3t_j^2)p+2t_jq]/(1+3t_j^2)$, which has squared norm two. Use $\mathbf1\pm h_j/4$. The same spherical proof applies and the rational formulas permit exhaustive exact determinant and wealth checks.

## Why the block length matters

Let $T=bN$. On each block take the same one-winner outcome $e_{y_j}$ in all $b$ slots. Any trader committed to one portfolio $w_j$ for the block earns $w_{j,y_j}^b$. A fixed comparator earns $u_{y_j}^b$. Thus the original log regret is exactly $b$ times the categorical log-loss regret on $y_1,\ldots,y_N$. For any deterministic frozen trader its predictive probabilities define a distribution $Q(y)=\prod_j w_{j,y_j}$ on such sequences. Put $L(y)=\max_u\prod_j u_{y_j}$ and $C_{N,d}=\sum_yL(y)$. The distribution $P^*(y)=L(y)/C_{N,d}$ satisfies

$$
 \mathbb E_{P^*}\log[L(y)/Q(y)]
 =\log C_{N,d}+D_{\rm KL}(P^*\|Q)\ge\log C_{N,d}.
$$

This also applies to each seed of a randomized trader and yields a fixed sequence on which its expected regret meets the bound. Grouping by counts, $C_{N,d}=\sum_{\sum_i n_i=N}\binom{N}{n_1,\ldots,n_d}\prod_i(n_i/N)^{n_i}$ with $0^0=1$. For fixed $d$, limit the first $d-1$ counts to integers between $N/(2d)$ and $N/d$. This gives $\Omega_d(N^{d-1})$ types. The last count lies between $N/d$ and $N$, and Stirling's inequalities bound each retained summand below by $c_dN^{-(d-1)/2}$. Increasing the fixed additive constant handles small $N$. Hence some market forces expected regret at least

$$
 \frac{b(d-1)}{2}\log(T/b)-O_d(b).
$$

In addition, a fixed first block alone forces at least $b\log d$ on some first outcome against its point-mass comparator when $N=1$. The entire market can even be the same outcome for every block; later plays cannot exceed the comparator. For randomized plays apply Jensen and average the first outcome uniformly. Together the bounds rule out rescuing the unrestricted target by freezing arbitrary growing block lengths. Every one-winner lower-bound market uses at most $d$ raw rays. The lower bound concerns algorithms which commit to the block; the original game permits reacting to each new return.

The single-round portfolio regret benchmark is the one in [Cover (1991)](https://doi.org/10.1111/j.1467-9965.1991.tb00002.x) and [Jézéquel, Ostrovskii and Gaillard](https://doi.org/10.1287/moor.2023.0175). The categorical counting argument is the normalized maximum-likelihood lower bound, and the derivation above is included to specify its application to frozen portfolios.

## Local verification

`BlockAggregation.lean` passed Lean 4.24.0 with mathlib. It proves the positive-gain logarithmic block inequality, the finite-dimensional synthetic-gain identity, and unit gain at the play. The three declarations use only `propext`, `Classical.choice` and `Quot.sound`. Neither the plane learner nor the categorical lower bound is formalized by that file. For the displayed rational construction with 12 pairs, Python's exact fractions gave strictly nonzero determinants for all 2,024 triples of the 24 rows, pair means exactly one in every coordinate, and a smallest row entry of 4203/5908.
