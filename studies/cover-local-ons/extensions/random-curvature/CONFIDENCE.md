# A confidence bound with a comparator-dependent remainder

Shifan Zhang, 3 December 2026. Uses the dyadic version and notation of PROOF.md. This derivation was assisted by OpenAI Codex.

Let the market choose its row after seeing the current trade and before the fresh retention bit. Fix \(C\ge0\) before trading and put \(L=C+7\). Write \(D_t(u)=\ell_t(u)-\ell_t(p_t)-g_t^\top(u-p_t)\ge0\). With probability at least \(1-\delta\), simultaneously for all prefixes \(n\le T\) and all \(u\) in the floored simplex, the algorithm satisfies
\[
 R_n(u)\le B+3+L^2\{\log(1/\delta)+(d-1)\log(1+2/\rho)\}
 +\sum_{t\le n}(I_t/q_t-1)_+[D_t(u)-Cq_t]_+,\qquad
 \rho=a/[32T^2].
\]
For a single predetermined \(u\), omit the covering-number term and replace 3 by 2. The same bit controls retention, the volume increment and the cost of a restart. On any realized prefix the residual only charges retained dates. This is a conditional improvement on the expectation theorem, not an unconditional high-probability solution.

**Accounting.** Before taking expectations in the epoch telescope, use the old-norm stability estimate in PROOF.md. It bounds the miss by \(\epsilon+2s+I(s/(q+s))^2/8\). Charge \(B/M\le1/2\) per hit for all restarts and \(B\) initially. Thus the excess after subtracting \(B+n\epsilon\) is bounded by a sum of
\[
 Y=2s + I[(s/(q+s))^2/8-8\log(1+s/q)+B/M]+(I/q-1)D_t(u).
\]
Replace \(D_t(u)\) by \(d_t=\min(D_t(u),Cq)\) and charge the displayed positive tail. Denote the clipped increment by \(Y'\). Its conditional mean is at most \(2s+s/8-4s+(s+1/T)/2=-11s/8+1/(2T)\). The centered increment is \((I-q)c_t\) with
\[
 c_t=(s/(q+s))^2/8-8\log(1+s/q)+B/M+d_t/q,\qquad |c_t|\le L .
\]
It has conditional variance at most \(L^2q\). For \(\eta=L^{-2}\), apply \(e^z\le1+z+z^2\) for \(|z|\le1\), then \(1+x\le e^x\). It follows that
\(\mathbb E[e^{\eta(Y'-3/(2T))}\mid\mathrm{past},r_t]\le1\) since \(q\le s+1/T\). Multiplication and the maximal inequality for a nonnegative supermartingale prove the fixed-comparator statement.

**Hindsight and continuity.** A deterministic Euclidean \(\rho\)-net with centers in the floored simplex can be chosen of size at most \((1+2/\rho)^{d-1}\), by packing disjoint balls in the affine hull about a set in the unit ball around uniform. Union bound at those centers. The regret is \(T/a\)-Lipschitz in \(u\), and each \(D_t\) is \(2/a\)-Lipschitz. The tail sum is at most \(4T^2/a\)-Lipschitz because \(q^{-1}<2T\). Moving to the nearest center therefore costs less than one. Smoothing an arbitrary boundary comparator costs at most one in its actual regret; the tail must be evaluated at the smoothed comparator. Since the event is uniform it applies to a comparator selected after the adaptive market is realized.

**What remains.** A single retained row can have \(D_t(u)/q_t\) large. The expectation proof cancels its signed cost for a predetermined comparator. The confidence bound isolates the price of retaining rows for which this cancellation cannot be used pathwise. Neither the net nor the comparator is part of the trading algorithm. Computing the diagnostic retrospectively may require a log of the retained observations across epochs.
