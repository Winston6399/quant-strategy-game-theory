# Confidence amplification by capturing a prefix gain

Shifan Zhang · 3 December 2026 · AI-assisted mathematical research note.

**Result.** On every nonanticipating market, with probability at least \(1-\delta\), simultaneously for every \(n\le T\), the realized regret against the best fixed portfolio in hindsight is \(O(d\log(1+T)+\log(1+\log(1/\delta)))\). The number of real operations per round is polynomial in \(d,\log(1+T),\log(1/\delta)\) on every realization. No comparator-dependent remainder appears. The market may observe current portfolios before choosing the row, but not the private fresh retention bits that will update the copies after the row. The deterministic all-realizations problem remains open. The following proof uses the constrained base from PROOF.md, so it does not require a confidence result for the rounded bit algorithm.

## The deterministic suffix portfolio

Fix \(2\le d\le T\). Let a deterministic portfolio algorithm have regret at most \(g=\operatorname{poly}(d,\log T)\) on every dyadic interval when freshly initialized there, with polynomial worst-round resources. Mhammedi--Rakhlin (COLT 2022), Theorem 17, gives \(O(d^2\log^5(2T))\) and \(O(d^3\log^2(2T))\) per round; short horizons can instead play uniform if needed. Use copies on the dyadic intervals in a complete padded binary tree of length less than \(2T\) (length \(T\) if a power of two). For a partial block ending at the horizon, extend with flat returns for the regret argument. Give each of the fewer than \(4T\) sleeping experts equal prior. At each date the bank plays a weighted average of active experts, with weights proportional to their current masses. Update only active masses by their gain divided by the bank gain. Mass totals stay one. For each block the initially untouched expert finishes with mass at most one, so the bank loses at most \(\log(4T)\) more than that expert on its block or initial part. At most one expert per depth is active; inactive future experts are instantiated at the common initial mass when needed. A suffix or arbitrary interval ending at any \(n\le T\) has a disjoint dyadic decomposition with at most \(2(1+\lceil\log_2 T\rceil)\) blocks (at most two maximal blocks per length). The bank's regret on every such interval to any fixed \(u\) is bounded by
\[
 G=2(1+\lceil\log_2 T\rceil)(g+\log(4T)).
\]
This is a coarse, polynomial budget. Only its logarithm enters the final regret through the number of copies. One may size the construction using a polynomial upper bound on the constants in the chosen bank theorem.

## Wealth of switched accounts

Independently randomize \(K\) copies of the constrained algorithm. For each copy and each date \(h=0,\ldots,T\), allocate \(1/[K(T+1)]\) initially to the strategy which uses the copy through \(h\) and the same suffix bank thereafter. Mixing the accounts by actual current wealth is self-financing. Only the live wealth per copy and a single switched balance need tracking. Before the first trade transfer the share for \(h=0\) to the bank. After day \(t<T\) transfer the fraction \(1/(T-t+1)\) of each remaining live balance to the bank. The account for \(h=T\) always follows the copy.

Write \(R_i(t,u)=\log(W_t(u)/W_t(i))\). If any copy has \(R_i(h,u)\le-G\) for some \(h\le n\), its account switching at \(h\) has regret at most zero before its initial allocation cost, even when the bank is compared with \(u\) at a later random date. Otherwise, if some \(R_i(n,u)\le D\), its never-switched account has regret at most \(D\). Hence a master regret greater than \(D+\log[K(T+1)]\) requires all copies to have avoided the first crossing and to have regret greater than \(D\) at \(n\), for \(D\ge0\).

## Product bound for an adaptive market

First fix \(u\) in the floor-\(a\) simplex, \(a=1/[d(T+1)]\). For copy \(i\) take the potential \(Z_i=\min F-\min F_0-\sum_{\text{current epoch}}h_j(u)-(B/M)k\) from the finite-tree argument in main.tex. It starts at zero, is at most \(B\) on every prefix, and its reset value is zero. Each round, conditional on the full joint past, current plays and return, satisfies
\[
 \ell_t(p_i)-\ell_t(u)+ Z_{i,t-1}-\mathbb E Z_{i,t}\le\gamma,\qquad
 \gamma=1/(16T)+1/(2T).
\]
Independence of a copy's new private bits from this conditioning is sufficient. All states and trades of all copies before the new bits can be conditioned on; the return need not be independent of them.

Stop copy \(i\) **only in the proof** the first time \(\sigma_i\) its regret reaches or falls below \(-G\). Let \(L=\log(1/a)\). Since each comparator coordinate is at least \(a\), its one-step gain is at least \(a\) times the best asset gain. Therefore its stopped regret is always at least \(-G-L\), including the crossing step. With \(j=t\wedge\sigma_i\), put
\[
 S_i(t)=R_i(j,u)-Z_{i,j}+B+G+L+\gamma(T-j),\qquad
 A=S_i(0)=B+G+L+\gamma T .
\]
These processes are nonnegative. Each has conditional expected next value at most its previous value by the local drift. After conditioning also on the day's return, the next stopped factors depend on disjoint fresh bits, since the current regret and the decision whether the first crossing occurs today are determined before the bits. Thus their product divided by \(A^K\) is a nonnegative supermartingale, even with common adaptive returns. No independence of entire trajectories under such a market is asserted.

At a failure time all \(K\) factors exceed \(D+G+L\) because \(Z_{i,t}\le B\). Ville's inequality bounds the probability of any such time by \((A/(D+G+L))^K\). Take \(D=2(B+\gamma T)\), so \(D+G+L=A+B+\gamma T>A\).

Use a deterministic Euclidean \(\rho=a/T\) net of the floored simplex with at most \(N=(1+2/\rho)^{d-1}\) points by volume packing in its affine hull. Master regret is \(T/a\)-Lipschitz in its comparator, regardless of the master's own weights. Choose
\[
 K=\max\left(1,\left\lceil\frac{\log N+\log(1/\delta)}
 {\log(1+(B+\gamma T)/A)}\right\rceil\right).
\]
Union bounding the preceding time-uniform result gives master regret at most \(D+\log[K(T+1)]+2\) for the best arbitrary simplex portfolio at every prefix. One unit pays for the net and one for comparator smoothing. The net and \(u\) are used only in the proof. The bound on \(K\) is polynomial because \(\log(1+x)\ge x/(1+x)\) and \(A\) is polynomial in \(d,\log T\); in particular the regret cost of changing \(\delta\) grows at most as \(\log(1+\log(1/\delta))\). For \(d>T\) use uniform. All performance statements above use the real-arithmetic model.

## Quantifiers and limiting cases

**Strengthening which removes even the double logarithm in regret.** Let \(x=(B+\gamma T)/A\in(0,1]\) and \(\theta=x/16\). Form instead the product of the buffered factors \(J_i=(1+S_i/A)/2\). It starts at one and is a nonnegative supermartingale by the same conditional factorization. Define a good copy for comparator \(u\) and prefix \(n\) by either a previous crossing or \(R_i(n,u)\le D\). A good copy contributes at least \(e^{-D}W_n(u)/[K(T+1)]\) through one of its accounts. Every bad copy has \(J_i>1+x/2\); every other copy has \(J_i\ge1/2\). If at most \(\theta K\) copies are good, the log product is at least
\[
 K[\log(1+x/2)-\theta\log(2+x)]\ \ge\ K[x/4-2\theta]=Kx/8 .
\]
Take \(K=\lceil8(\log N+\log(1/\delta))/x\rceil\). A net union bound and Ville imply that on one event of probability at least \(1-\delta\), more than \(\theta K\) copies are good at every prefix for every net point. Summing their distinct initial account allocations eliminates \(\log K\). Consequently the regret to the best unrestricted portfolio is at most
\[
 2(B+\gamma T)+\log[16(T+1)/x]+2=O(d\log(1+T)),
\]
**with no dependence on confidence in the regret constant**. Higher confidence is paid for in worst-round runtime and space. This is the main form used in the manuscript. The bank-only pathwise cap \(G+\log(T+1)\), combined with \(\delta=1/[T^2(1+G)]\), also gives \(O(d\log(1+T))\) expected regret to the realized hindsight optimum under an adaptive market.

The confidence is an input that determines the number of copies. The double logarithm in regret does not give this dependence for a fixed unmodified one-copy process. No part requires deciding when the unknown hindsight comparator crosses the threshold. The baseline alone gives a coarser deterministic pathwise cap since the account with switch date zero has total initial mass \(1/(T+1)\). A direct wealth mixture with a bank from time zero would miss the wealth accumulated by an unusually successful copy before it switches.

Primary bank reference: [Mhammedi and Rakhlin, Theorem 17 and Section 4](https://proceedings.mlr.press/v178/mhammedi22b/mhammedi22b.pdf).
