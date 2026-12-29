# Cover portfolios from marginal quantiles

Research checkpoint, 2026-12-02. Prepared with OpenAI Codex assistance for Shifan Zhang. The propositions below have mathematical proofs. The algorithm counts calls to an exact scalar marginal quantile oracle under a nonnegative log-concave posterior. This is stronger access than independent joint samples. Evaluating a general posterior quantile from the stream remains open here.

## The portfolio guarantee

Before round $t$, let $m_i>0$ be coordinate $i$'s mean under the uniform-prior Cover posterior. A query $(i,u)$, $u>0$, returns the coordinate quantile $g_i(u)=F_i^{-1}(1-e^{-u})$. For $d\ge2$ the posterior has a positive density in the simplex interior. Each coordinate and its survival function are log-concave by Prékopa's theorem. Thus the cumulative hazard is convex and increasing and its inverse $g_i$ is nonnegative, increasing and concave. In the trivial one-asset case the allocation is known.

**Proposition.** For any deterministic sequence of nonnegative nonzero returns, and any deterministic per-round integers $n_t\ge n_0$ for a universal constant $n_0$, there is an online rule using at most $3dn_t+O(d)$ marginal quantile queries per round such that

$$
\mathbb E R_T\le R_T^{\rm Cover}+C\sum_{t=1}^T n_t^{-5}.
$$

The additional scalar work is $O(dn_t\log n_t)$ in exact real arithmetic with independent uniform variates and elementary functions. This includes sampling the numerical integration residuals. The queries themselves have unspecified cost. Taking $n_t=\max(n_0,\lceil t^{1/5}\rceil)$ gives additional expected regret $O(\log(T+1))$ on general sequences. It still takes polynomial-in-$t$ quantile queries and does not solve the original worst-case running-time problem. The rule requires no list of templates and stores no high-order moments. The geometric mesh below consists of scalar integration nodes that are generated directly from $n_t$.

## A relative-accuracy quadrature lemma

Write $g=g_i$, $m=\int_0^\infty g(u)e^{-u}du$. The change of variables $U\sim{\rm Exp}(1)$ gives $g(U)\sim F_i$. Since $g$ is increasing, $g(1)\le em$. Concavity and nonnegativity imply $g(u)\le u g(1)$ for $u\ge1$. The curvature measure $\nu=-g''$ on $(0,\infty)$ satisfies

$$
\int_{(0,\infty)}\min(1,v)\,\nu(dv)\le g(1).
$$

Indeed, let $D=g'_+$, $b=\lim_{s\to\infty}D(s)\ge0$. Integration of $D(s)=b+\nu((s,\infty))$ from 0 to 1 by Tonelli gives the left-hand side as $g(1)-g(0+)-b$. This holds for measures with atoms and for unbounded slopes at zero.

For $n\ge2$ take the increasing mesh

$$
0, (1/n)^2,\ldots,1,\quad
1+4\log(n/(n-1)),\ldots,R=1+4\log n .
$$

Write its nodes as $a_j$ in increasing order, with $a_0=0$. Query the positive nodes. On each mesh interval $[a_j,a_{j+1}]$ starting at $a_j\ge 4/n^2$, let $L$ be the chord of $g$. On the initial interval $[0,4/n^2]$ and the final tail $(R,\infty)$, put $L=0$. Endpoint conventions do not affect any integral.

Define a computable envelope $E$ for the weighted residual $e^{-u}(g-L)$. On the initial interval take $E=g(4/n^2)$. On the right tail take $E=g(1)u e^{-u}$. On each interior interval set

$$
s_j=\frac{g(a_{j+1})-g(a_j)}{a_{j+1}-a_j},\qquad
E(u)=e^{-a_j}(u-a_j)(s_{j-1}-s_j).
$$

All slopes used here have queried endpoints, including the predecessor of the first interior interval. By concavity the extrapolated previous chord bounds $g$ from above and the current chord bounds it from below, so indeed $0\le e^{-u}(g-L)\le E$.

**Envelope mass.** Write $W=\int E$. There is a universal $C_1$ such that $W\le C_1g(1)/n^2$. The initial mass is at most $4g(1)/n^2$. The tail mass is $g(1)(R+1)e^{-R}=O(g(1)/n^2)$. The interior mass on cell $j$ is exactly $e^{-a_j}(a_{j+1}-a_j)^2(s_{j-1}-s_j)/2$. The slope difference is bounded by $\nu((a_{j-1},a_{j+1}))$, as the preceding secant lies below the right derivative at $a_{j-1}$ and the present one lies above the left derivative at $a_{j+1}$. For every $v$ in that open two-cell interval,

$$
e^{-a_j}(a_{j+1}-a_j)^2\le C_2 n^{-2}\min(1,v).
$$

On the quadratic mesh $j\ge2$, use $(2j+1)^2\le25(j-1)^2$. If the left endpoint is $1$, the preceding node is $(1-1/n)^2\ge1/4$, and the next increment is at most $8/n$. On the logarithmic mesh $a=1+4\log(n/k)$, $2\le k<n$, use $e^{-a}=e^{-1}(k/n)^4$ and increment $4\log(k/(k-1))\le8/k$. Each $v$ belongs to at most two open two-cell intervals. Integrate the last displayed bound against $\nu$ and use the curvature estimate to complete the proof.

Define $A=\int e^{-u}L(u)du$, computed by exact integration of exponential-affine terms. Then $A\le m\le A+W$. If $W>0$, draw $n$ independent $U_k$ from the density $E/W$ and return

$$
\widehat m=A+\frac Wn\sum_{k=1}^n
\frac{e^{-U_k}(g(U_k)-L(U_k))}{E(U_k)}.
$$

Return $A$ when $W=0$. The ratio lies in $[0,1]$ almost surely. Thus $\mathbb E\widehat m=m$, $|\widehat m-m|\le W=O(m/n^2)$ pathwise, and $\operatorname{Var}(\widehat m)\le W^2/(4n)=O(m^2/n^5)$. This estimator uses at most $2n$ deterministic and $n$ randomized queries per coordinate. The constants are independent of $g$, the horizon, the dimension and the scale of $m$.

**Sampling the envelope with bounded work.** Precompute cell masses and their cumulative sums. Binary search chooses a cell with a single uniform variate. Conditional on the initial cell, sample uniformly. On an interior cell of length $h$, return $a_j+h\sqrt V$ with $V$ uniform. On the right tail return $R+Z$, choosing $Z\sim{\rm Exp}(1)$ or $Z\sim{\rm Gamma}(2,1)$ with probabilities $R/(R+1)$ and $1/(R+1)$, respectively. A shape-two gamma is the sum of two independent exponentials. This implements the stated operation count without an acceptance loop.

## From coordinates to log wealth

Compute one such estimate $\widehat m_i$ per coordinate and invest $w_i=\widehat m_i/S$ for $S=\sum_i\widehat m_i$. For $n\ge n_0$, the pathwise error bound guarantees $\widehat m_i\ge m_i/2>0$. For a fixed nonzero nonnegative current return $r$, put $M=r^\top m$ and $Z=r^\top\widehat m/M$. Then $\mathbb E Z=\mathbb E S=1$, $Z\ge1/2$, and by convexity of the square,

$$
\mathbb E(Z-1)^2
\le\sum_i\frac{r_i m_i}{M}\,\mathbb E(\widehat m_i/m_i-1)^2
=O(n^{-5}).
$$

No independence between coordinates is required for this step. Taylor's theorem gives $-\log Z\le -(Z-1)+2(Z-1)^2$ on $Z\ge1/2$, and Jensen gives $\mathbb E\log S\le0$. The expected excess log loss is therefore at most $C n^{-5}$, by the identity $\mathbb E[\log S-\log Z]$ for this loss. Sum over rounds. Centering the coordinate estimates before normalization matters because the normalized vector need not be unbiased.

**Simultaneous guarantee.** For any $0<\delta<1$, with probability at least $1-\delta$, at every horizon $T$ the additional regret is bounded above by

$$
C\sum_{t=1}^T n_t^{-5}+\log(1/\delta).
$$

The assertion continues to hold if $n_t$ and the return are fixed conditionally on the past before the current random estimates are generated. The market can depend on earlier actions. It cannot inspect the current random allocation before choosing that return. To prove the claim, apply the weighted-square argument above to $S$ as well (take all $r_i=1$). Both $S$ and $Z$ have mean one and mean-square deviations of order $n^{-5}$. For $z\ge1/2$ and all $s$,

$$
\frac{s}{z}\le 1+s-z+(s-1)^2+3(z-1)^2 .
$$

Indeed the remainder is $[(z-1)^2-(s-1)(z-1)]/z$ and the square $(s+z-2)^2$ is nonnegative. Thus the conditional expectation of $S/Z$ is bounded by $1+C n^{-5}$. But $S/Z$ is the ratio of the exact Cover gain to the algorithm's gain. Dividing the successive product of these ratios by $\prod_{t\le T}(1+C n_t^{-5})$ gives a nonnegative supermartingale starting from one. Ville's inequality and $\log(1+x)\le x$ give the result.

## Position relative to the existing sample lower bound

The scalar rate agrees with the classical root-mean-square exponent $5/2$ for randomized quadrature of univariate convex functions. The explicit proof above uses an exponential weight, a relative error normalized by the unknown mean, and no bounded endpoint derivatives. The portfolio consequence uses positivity to handle arbitrary nonnegative returns. The posterior sample lower bound in the separate manuscript concerns independent joint samples with weights chosen before sampling. Coordinate quantiles cannot be computed at unit cost from such samples. The unknown cost of streaming marginal-quantile evaluation and the $t^{1/5}$ query dependence both matter for the original open problem. No computational separation of equivalent access models is claimed.

Prior work on randomized scalar quadrature is discussed by [Erich Novak, Some Results on the Complexity of Numerical Integration](https://arxiv.org/abs/1409.6714) and in [Numerical Integration of Univariate and Multivariate Convex Functions](https://d-nb.info/1367258901/34). For the log-concave marginal theorem used at the start, see [Prékopa's paper](https://rutcor.rutgers.edu/Prekopa/pdf/SCIENT2.pdf).
