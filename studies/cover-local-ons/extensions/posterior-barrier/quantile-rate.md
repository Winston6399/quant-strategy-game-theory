# Optimal scalar quantile integration for log-concave returns

Research checkpoint for Shifan Zhang, 2026-12-02, prepared with OpenAI Codex assistance. This note supersedes the fifth-power rate in the companion [first-order construction](quantile-quadrature.md) for log-concave densities. Both notes count exact marginal quantile queries. No implementation of a general streaming quantile oracle is assumed available.

## The two results

1. Given exact quantiles of a nonnegative random variable with a log-concave density and positive mean $\mu$, at most $3n+1$ queries suffice to produce an unbiased estimator with mean-square relative error $C n^{-7}$ and pathwise relative error $C n^{-3}$. The constant is universal. Conversely, every randomized algorithm using at most $n$ adaptive quantile queries has worst-case mean-square relative error at least $c n^{-7}$, even for smooth strictly log-concave densities on the interior of $[0,1]$.
2. For the uniform-prior Cover posterior on the simplex, use the scalar procedure for each coordinate and normalize the resulting vector. For any nonnegative, nonzero return sequence fixed in advance, this online rule satisfies

$$
\mathbb E R_T\le R_T^{\mathrm{Cover}}+C\sum_{t=1}^T n_t^{-7}
$$

for deterministic $n_t\ge n_0$, where $n_0$ is absolute. With probability at least $1-\delta$, simultaneously at every horizon, the same bound holds for the realized regret with an additional $\log(1/\delta)$. Conditional guarantees also permit predictable budgets and markets whose return is chosen before the current quadrature randomness. Setting $n_t=\max(n_0,\lceil t^{1/7}\rceil)$ gives $O(d\log(T+1))$ total regret with $O(d\,t^{1/7})$ exact marginal quantile queries per round for fixed confidence. Apart from the queries, the algorithm uses $O(d n_t\log n_t)$ elementary real arithmetic and random-number operations. The scalar lower bound concerns arbitrary log-concave inputs in the quantile black box. It establishes neither a lower bound for scalar marginals arising from market histories nor an online regret lower bound.

## Third-order shape of a quantile

Let $Q$ be the quantile function. On $(0,1)$, the positive profile $I(p)=f(Q(p))$ is concave. Indeed $Q'(p)=1/I(p)$, the profile is locally absolutely continuous, and $I'(p)=(\log f)'(Q(p))$ almost everywhere, which admits a nonincreasing representative. Thus $Q'=1/I$ is convex. Its distributional second derivative $\xi=Q'''$ is a nonnegative locally finite measure. This one-dimensional profile characterization is classical. [Bobkov and Madiman](https://arxiv.org/abs/1012.5457)

Put $B=Q(1-e^{-1})$. The survival function is log-concave by Prékopa, and $u\mapsto Q(1-e^{-u})$ is nonnegative, increasing and concave. Since its expectation at an exponential input is $\mu$, we have $B\le e\mu$. Concavity gives, for $0<p<1$,

$$
Q(p)\le B\max(1,\log(1/(1-p))).
$$

For $D(p)=\min(p,1-p)$ and $K(p)=[p(1-p)]^{5/2}$ we claim

$$
\int_0^1 K\,d\xi\le C\mu.
$$

To see this without assuming endpoint derivatives, let $\chi\colon[0,\infty)\to[0,1]$ be a smooth cutoff vanishing on $[0,1]$ and equal to one on $[2,\infty)$. Put $K_\epsilon(p)=K(p)\chi(p/\epsilon)\chi((1-p)/\epsilon)$ for $0<\epsilon<1/8$. The derivatives of $K$ of orders $k=0,1,2,3$ are bounded by $C_k D^{5/2-k}$. On either cutoff transition $D$ is between $\epsilon$ and $2\epsilon$. The product rule gives the uniform bound $|K_\epsilon'''(p)|\le C D(p)^{-1/2}$. Hence

$$
\int K_\epsilon\,d\xi=-\int K_\epsilon'''(p) Q(p)\,dp
\le C\int_0^1 D(p)^{-1/2} Q(p)\,dp \le C'\mu.
$$

The final integral is finite by the preceding logarithmic tail bound. Fatou's lemma proves the claim.

## Quadratic envelopes and the seventh power

Use $2n+1$ mesh points on $[0,1]$, with $n\ge4$. On the left set $a_j=(j/n)^6/2$ for $0\le j\le n$, and reflect the mesh by setting $a_{2n-j}=1-a_j$. Query all interior nodes and $B$. On every interval $[a_j,a_{j+1}]$ with $2\le j\le2n-3$, use the quadratic $L$ interpolating $Q$ at nodes $a_j,a_{j+1},a_{j+2}$. The quadratic $H$ through $a_{j-1},a_j,a_{j+1}$ is an upper bound and $L$ is a lower bound. In fact all third divided differences of $Q$ are nonnegative because $Q'''\ge0$ in distributions. To verify the divided-difference statement, mollify $Q$ locally, use the classical divided-difference mean-value theorem, and pass to the limit at the finitely many interior interpolation and evaluation points. The signs then follow from the two interpolation remainder products.

Let $c_j$ be the second divided difference at the right triple minus the second divided difference at the left triple. Then

$$
H(p)-L(p)=c_j(p-a_j)(a_{j+1}-p),\qquad
0\le c_j\le \tfrac12\xi([a_{j-1},a_{j+2}]).
$$

For the upper bound on $c_j$, first use the second-derivative mean-value theorem for local smoothings of $Q$. On the closed three-cell interval the range of their second derivative is bounded by the $\xi$-mass of a vanishing enlargement, as their third derivative is the convolution of $\xi$ with a nonnegative mollifier. Passing to the limit gives the displayed closed-interval bound. Nonnegativity of $c_j$ also follows by multiplying the third divided difference on the four nodes by $a_{j+2}-a_{j-1}$.

Writing $h_j=a_{j+1}-a_j$, every $v\in[a_{j-1},a_{j+2}]$ satisfies

$$
h_j^3\le C n^{-3}D(v)^{5/2}.
$$

By reflection take $2\le j<n$. We have $h_j\le 3(j+1)^5/n^6$ and $D(v)\ge(j-1)^6/(2n^6)$, including the last cell adjoining the midpoint. Use $(j+1)/(j-1)\le3$. Each point belongs to at most four closed three-cell intervals, including overlaps at grid nodes. Since $D^{5/2}\le 2^{5/2}K$, the sum of the interior envelope integrals is at most

$$
\sum_j c_j h_j^3/6\le C n^{-3}\int K\,d\xi\le C'\mu n^{-3}.
$$

On the two remaining ends put $L=0$. Write $\eta=a_2=32/n^6$. On $[0,\eta]$ bound $Q$ by $Q(\eta)\le B$ and on $[1-\eta,1)$ bound it by $B\log(1/(1-p))$. Their total envelope mass is bounded by $B\eta(2+\log(1/\eta))=O(\mu n^{-3})$.

We have constructed a piecewise lower function $L$ and a nonnegative explicit function $E$ (the two tail bounds or $H-L$) with $0\le Q-L\le E$. The integrals $A=\int L$ and $W=\int E$ have closed forms, and $W\le C\mu n^{-3}$. Use $n$ independently drawn residual locations $P_k$ of density $E/W$ and output

$$
\widehat\mu=A+\frac Wn\sum_{k=1}^n \frac{Q(P_k)-L(P_k)}{E(P_k)} .
$$

Return $A$ when $W=0$. The correction is bounded between zero and $W$, is unbiased for $\mu-A$, and has variance at most $W^2/(4n)$. This proves the upper bound. Choosing $n$ above an absolute constant ensures $A\ge\mu/2$, even if individual quadratic approximants take negative values.

Cell masses and cumulative sums take $O(n)$ operations. Binary search selects a residual cell in $O(\log n)$. On an interior cell, a rescaled median of three independent uniforms has the required beta $(2,2)$ density. Use a uniform point on the left tail. On the right tail write $p=1-\eta v$. The density of $v$ is proportional to $\log(1/\eta)-\log v$ on $(0,1)$. Mix a uniform and the product of two independent uniforms with weights $\log(1/\eta)$ and $1$. No rejection step is required.

For the portfolio statement use the mean-square and pathwise bounds just proved in the companion note's normalization and nonnegative-supermartingale proof, with $n^{-7}$ replacing $n^{-5}$. Prékopa applies to every coordinate of the Cover posterior on every finite history. Equal-cost exact quantiles and exact joint draws are distinct oracle assumptions.

## Minimax lower bound in the scalar access model

Take the quantile $Q_0$ of the density proportional to $e^{-x^2}$ on $[0,1]$. It is smooth with derivative bounded away from zero on $[1/4,3/4]$. Fix a nonnegative nonzero smooth bump $\phi$ compactly supported in $(0,1)$. Partition $[1/4,3/4]$ into $2n$ intervals $[b_j,b_j+h]$ with $h=1/(4n)$. For independent fair signs $\sigma_j$, define

$$
Q_\sigma(p)=Q_0(p)+\varepsilon h^3\sum_{j=1}^{2n}\sigma_j
\phi((p-b_j)/h).
$$

The perturbations have disjoint supports and uniformly $O(\varepsilon)$ norm through the third derivative. For sufficiently small fixed $\varepsilon>0$, $Q_\sigma$ is increasing and agrees with $Q_0$ near both endpoints. It specifies a distribution on $[0,1]$. For its density $f_\sigma$,

$$
(\log f_\sigma)''(Q_\sigma(p))
=\frac{2(Q_\sigma''(p))^2-Q_\sigma'(p)Q_\sigma'''(p)}
       {(Q_\sigma'(p))^4}.
$$

This expression is $-2$ at $Q_0$ and varies continuously and uniformly under the displayed $C^3$ perturbations on the compact central interval. Taking $\varepsilon$ small enough makes it at most $-1$ there for every $n$ and every sign vector. Elsewhere the baseline density is unchanged. The construction therefore stays within the claimed density class.

Every sign adds its sign times $b=\varepsilon h^4\int_0^1\phi$ to the mean. A query can touch at most one bump. Condition on the internal randomness and strengthen the oracle by revealing the associated sign at every visited interval. After $n$ adaptive queries at least $n$ signs remain independent and fair conditional on the transcript, since decisions use only previously revealed signs. Conditional variance of the mean is at least $n b^2=c n^{-7}$. The mean-square error under this prior is at least the expected conditional variance, for any estimator. The support bound $\mu_\sigma\le1$ transfers this lower bound to the mean-square relative error. At least one input attains the lower bound.

The bump-information argument is classical in randomized quadrature. The matching rate here applies to a relative scalar mean error with quantile access to log-concave densities, including densities whose quantile derivatives are unbounded at the endpoints. A systematic novelty audit of this precise formulation is pending. [Novak on randomized integration complexity](https://arxiv.org/abs/1409.6714)

## Verification scope

Lean 4.24.0 and mathlib checked the wealth-ratio estimate used in the simultaneous guarantee and the scalar positivity-floor implication in [QuantileQuadrature.lean](QuantileQuadrature.lean). Its third declaration checks the companion note's older quadratic mesh. The weighted derivative estimate, the sixth-power mesh, the lower bound, and the full algorithm have paper proofs.
