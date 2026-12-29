# Random curvature retention for adversarial universal portfolios

Shifan Zhang · mathematical checkpoint · 2 December 2026. OpenAI Codex assisted with the construction, proofs, verification and writing.

**Claim being checked.** For each fixed sequence of nonnegative nonzero returns, a randomized, proper online algorithm attains expected log-wealth regret \(O(d\log(1+T))\), using \(\operatorname{poly}(d,\log(1+T))\) real arithmetic operations **on every round on every coin path**. The expectation is over private coins. A deterministic or almost-sure regret guarantee is a further question. Here a real arithmetic operation includes logarithms, square roots and comparisons. The horizon is known. Each round uses at most \(\lceil\log_2 T\rceil\) independent fair bits.

## State and update

Assume \(2\le d\le T,\ T\ge2\), put \(a=1/[d(T+1)]\), use \(D=\{x\in\Delta_d:x_i\ge a\}\), and use orthonormal tangent coordinates. Let \(\lambda=16384,\ \mu=16\).
In each epoch initialize \(L=-\lambda\sum_i\log x_i\), an affine term \(A=0\), and maintain \(H=\nabla^2 L,\ V=\tfrac12\log\det H,\ F=L+A+\mu V\). For data row \(r\), \(\ell(x)=-\log(r^\top x)\). All projected derivatives below are in the affine chart. Play \(p\in D\) with variational gap \(\sup_{x\in D}\nabla F(p)^\top(p-x)\le\epsilon=1/(16T)\), before observing \(r\). After observing \(r\), set \(g=\nabla\ell(p),\ s=g^\top H(p)^{-1}g,\ K=2^{\lceil\log_2 T\rceil},\ q=\max(1,\lceil Ks\rceil)/K\). Draw \(I\sim\mathrm{Bernoulli}(q)\), privately after observing the return. The dyadic threshold can be found by binary search and sampled with exactly \(\log_2 K\) fair bits. Thus \(s\le q\le s+1/T\) and \(1/q\le K<2T\). Use the loss
\[
 h(x)=\ell(p)+g^\top(x-p)+\frac Iq[\ell(x)-\ell(p)-g^\top(x-p)].
\]
Insert \((I/q)\ell\) into \(L\) only on success, add \((1-I/q)[\ell(p)+g^\top(x-p)]\) to \(A\), and update \(V\). The point and first derivative of \(h\) at the trade equal those of \(\ell\) for both coin outcomes. Conditional on the past and row, \(E h(x)=\ell(x)\) for each fixed comparator \(x\). Affine constants can be dropped in the implementation. Normalize returns by their maximum.

Define
\[
 B=\lambda d\log(1/a)+\tfrac\mu2(d-1)\log((2T^2+\lambda)/a^2).
\]
Immediately after the \(M=\lceil2B\rceil\)-th successful insertion in one epoch, clear its state for the next round. The final updated objective on the closing round is included in the accounting. No iterations depend on the waiting time between stored rows.

## Conditional cost of one update

Let \(H=H(p)\) refer to the old epoch, \(\|y\|_H^2=y^\top Hy\). Each old or incoming log row \(b\), including coordinate barriers, has
\[
 |D_y\log(b^\top p)|\le \max_i |(Uy)_i|/p_i\le \|y\|_H/\sqrt\lambda .
\]
Here \(U\) is the orthonormal tangent embedding and the first inequality is a weighted average. Hence \(0\le s\le1/\lambda\), so \(0<q\le1\). For old \(H\) at \(p\),
\(|v^\top (D_y H)v|\le 2\|y\|_H(v^\top Hv)/\sqrt\lambda\) by differentiating its sum of positive rank-one terms. With the probability \(q\) held fixed when differentiating the **updated objective**, the determinant increment at the played point is
\[
 \Delta V=\tfrac I2\log(1+s/q),\qquad
 \|\nabla\Delta V\|_{H^{-1}}\le\frac{2I}{\sqrt\lambda}\frac{s}{q+s}.
\]
Indeed \(D_y g=(g^\top y)g\) for the negative log gradient and differentiate \(s=g^\top H^{-1}g\). This computation treats \(s(x)\) as the new row leverage evaluated at a generic \(x\) in the old metric at \(x\).

Let \(F^+\) be the new objective, and \(b=\|\nabla(h+\mu\Delta V)(p)\|_{H^{-1}}\). Then, pointwise and conditionally in mean square,
\[
 b\le\sqrt s+\tfrac{2\mu I}{\sqrt\lambda}\tfrac{s}{q+s}
 \le1/128+1/8,\qquad E b^2\le(2+8\mu^2/\lambda)s=\tfrac{17}8s .
\]
For the first bound use \(s\le q\). For the second use \(E I=q\) and \(q(s/(q+s))^2\le s\). Cauchy--Binet makes the **new** \(V\) convex, since its determinant is a positive sum of products of inverse squared affine gains. The added loss is convex since \(I/q\ge0\). Linearize every part of \(F^+\) except for the old \(L\). Throughout a segment of old metric length at most one, every old positive affine gain increases by a factor at most \(1+1/\sqrt\lambda\). Integration gives, for \(D_p=\|y\|_H\le1\) and feasible \(p+Uy\),
\[
 F^+(p+Uy)-F^+(p)\ \ge-\epsilon-bD_p+\tfrac12(128/129)^2D_p^2.
\]
At \(D_p=1\) the lower bound is positive. Convexity on rays puts any minimizer within radius one, even if \(p\) is on the floor. Completing the square gives \(F^+(p)-\min_D F^+\le\epsilon+b^2\). Also
\(\mu E\Delta V=8q\log(1+s/q)\ge4s\), using \(\log(1+x)\ge x/2\) for \(0\le x\le1\). Since \(h(p)=\ell(p)\), the one-round inequality is
\[
 E[\ell(p)+\min F-\min F^+\mid{\cal F},r]\le \epsilon-s.
\]
The discarded constant is at least \(7s/8\). This bound applies without any sign assumption on an individual path's regret.

## Restart accounting and quantifiers

Fix \(u\in D\). At the end of every epoch, including truncated ones, \(\min F_{\rm end}\le\sum_{\rm epoch}h_j(u)-\lambda\sum_i\log u_i+\mu V_{\rm end}(u)\); the initial minimum is nonnegative. The coordinate part of \(H_{\rm end}(u)\) has operator norm at most \(\lambda/a^2\) and each retained observation has weight at most \(2T\) and row gradient norm at most \(1/a\). Therefore the regularizer difference costs at most \(B\) per epoch pathwise. If \(N\) is the number of nonempty epochs, then \(N\le 1+\sum I_t/M\) pathwise, and \(E\sum I_t=E\sum q_t\le1+E\sum s_t\). Telescoping over the epochs (or summing the per-round inequalities with their realized before/after states) gives
\[
 E\sum_t[\ell_t(p_t)-\ell_t(u)]
 \le T\epsilon+B(1+1/M)+(B/M-1)E\sum_t s_t .
\]
Here \(E\sum h_t(u)=E\sum\ell_t(u)\) follows round by round without conditioning on an epoch endpoint. This avoids bias from evaluating a randomly chosen comparator or conditioning a coin on the closing of an epoch. For a fixed price path choose the best fixed portfolio in hindsight, then give it a uniform admixture \(1/(T+1)\) to enter \(D\), at a total log-wealth cost at most \(T\log(1+1/T)\le1\). This proves \(E R_T\le B+2\). For \(d>T\ge2\), uniform trading gives \(T\log d=O(d\log(1+T))\) (e.g. \(\log(d/T)\le d/T\)); for \(d=1\) regret vanishes. The proof also gives expected regret to any predetermined fixed comparator against a nonanticipating adaptive market. Its best comparator chosen from the random realized trajectory requires a separate argument.

## Computation

Only the \(M\) retained rows, their weights, a vector of accumulated affine coefficients and a counter are needed. Each potential/gradient evaluation uses \(O(d^2(M+d)+d^3)\) arithmetic operations (tangent chart \(e_i-e_d\) can implement fixed-coordinate projections in linear time per row; alternatively precompute the orthonormal projection once per stored row). Factor \(H\) once and evaluate the row leverages in \(\nabla V\). All comparisons and derivative claims use an orthonormal chart; a fixed chart change shifts the log determinant by a state-independent constant. The following cold-start routine gives a worst-round bound independent of the realized history length. On \(D\), \(\|\nabla F\|\) and \(\|\nabla^2F\|\) are polynomial in \(d,T\). For instance the weights total at most \(2T^2\), every normalized row gradient has norm at most \(1/a\), and the affine coefficient has norm at most \(T(1+2T)/a\). Each Cauchy--Binet log summand has gradient norm at most \(2d/a\) and Hessian at most \(2d/a^2\). The Hessian of their log-sum-exp is the mean Hessian plus a covariance. Thus bounds \(G,J=[2^{18}d(T+2)]^{8}\) suffice for both derivatives. Also \(\nabla^2F\succeq\lambda I\) since the barrier provides this lower bound and all remaining curved terms are convex.

Set \(\eta=\epsilon/(4J+2G)\). At a feasible \(p\) within distance \(\eta\) of the true constrained minimizer \(v\), its variational gap is at most \((2J+G)\eta\) by the optimality inequality at \(v\). Seek objective gap at most \(\lambda\eta^2/2\) using exact-gradient central-cut ellipsoid in the affine hull from a unit ball centered at uniform. A homothetic copy of \(D\) centered towards \(v\), of scale \(\theta=\min(1/2,\lambda\eta^2/(16G))\), lies within objective gap \(2G\theta\) and contains a ball of radius \(\theta(1/d-a)\). Every feasibility or gradient cut preserves this ball until a feasible center of the desired accuracy occurs. Return the best feasible center. This costs \(O(d^2\log(dT))\) cuts, including one-dimensional bisection, and strong convexity implies the claimed distance. The input and output are in the unit-cost real arithmetic model. No storage or iteration bound here is in expectation.

## Remaining audit

The finite checks in check.py cover local geometry and two eight-round coin trees. Formal verification and the deterministic open question are tracked separately. Finite-bit sampling and adversaries reacting to internal random states are distinct questions. The proposed manuscript should identify every probabilistic quantifier explicitly.
