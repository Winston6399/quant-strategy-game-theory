# A two-row market on which one realization loses linearly

3 December 2026. This example concerns the exact-leader variant of the random curvature algorithm. Write \(x\) for the fraction invested in the first of two assets. On a path on which no row is retained, the nonlinear part of the objective remains the initial barrier
\[
 F_0(x)=-\lambda\log(x(1-x))+
 \frac\mu2\log\{\lambda[x^{-2}+(1-x)^{-2}]\},
\]
up to an additive chart constant. This is symmetric about \(1/2\), strictly convex and divergent at both endpoints. There is a unique interior solution \(x_*>1/2\) of \(F_0'(x_*)=2\). For all sufficiently large horizons the floor constraint includes this same point.

Repeat the fixed pair of normalized returns \((1,0)\) and \((1-b,1)\) with \(b=2/(1+2x_*)\). At the uniform play the first loss gradient in the scalar chart is \(-2\). After a miss the next leader is exactly \(x_*\), where the second loss gradient is \(b/(1-bx_*)=2\). After another miss the accumulated slopes cancel, so the pair repeats. The uniform comparator's gain relative to the algorithm over each pair is
\[
 (1-b/2)/(1-bx_*)=2x_*>1.
\]
Consequently on this coin path regret to uniform is \(\lfloor T/2\rfloor\log(2x_*)\). Every individual retention probability is strictly below one for \(T\ge2\), by \(s\le1/\lambda\) and the dyadic rounding rule. Thus the path has positive probability for each finite horizon. This separates the expected guarantee from a bound for every realization for this particular algorithm. It gives no fixed-confidence lower bound since the event probability may shrink with \(T\), and no impossibility result for other portfolio algorithms. An exact leader is used only to identify the period-two trajectory.
