# Finite precision for the single-step update

Research checkpoint, Shifan Zhang, 3 December 2026. AI-assisted derivation. This result concerns rational inputs and expected regret. The bit algorithm below is specified mathematically; fast.py implements the real-arithmetic formulas in binary64.

For rational returns with at most \(b_{\rm in}\) bits per numerator and denominator, the buffered, single-step strategy admits **worst-round bit cost polynomial in \(d,\log(T+1),b_{\rm in}\)** and \(O(d\log(1+T))\) expected regret. Time includes reading the row. The construction uses exact rational solves on the current retained rows but rounds both the played state and the aggregate affine vector. Without the latter rounding, old rational denominators can accumulate even when no rows survive.

### The stored and analytical states

Use \(2\le d\le T\), the affine chart \(x_d=1-\sum_{i<d}x_i\), and start each epoch at exact uniform. Retain the buffered rational rows and dyadic sampling probabilities exactly. The analytical potential is the same unbiased surrogate sum as in the single-step proof, evaluated at the **actually rounded** trades. Only its affine slope is stored approximately. After every affine addition round each of its \(d-1\) coefficients to the nearest multiple of \(1/N\). There is no need to store any affine constant. Write \(P=2^{20}[d(T+2)]^5\); choose \(N\) the smallest power of two at least \(P^{10}\). Compute the quasi-Newton direction using the approximate slope and exact rational metrics and leverages. Round the first \(d-1\) coordinates of the proposed next play to the same grid and obtain the last coordinate by subtraction. Reset to exact uniform on a full epoch. Use the integer cap \(2^{20}d\lceil\log_2(4d(T+1))\rceil\), which exceeds \(2B\) and preserves the row-count order. Only dyadic sampling compares leverage with a threshold; compute it from the actual position and the exact metric.

### The interior margin, before rounding

Write \(a=1/[d(T+1)]\); every buffered row obeys \(\min r_i'\ge a\sum r_i'\). At any interior \(x\) with analytical residual \(\|\nabla F(x)\|_{H^{-1}}\le1\), every coordinate exceeds \(1/P\). Indeed, in the tangent direction \(y=e_i-x\), set \(X=1/x_i\). The ambient norm of the analytical affine slope is at most \(A_*=T(1+2T)/a\) (lift each true loss gradient by its ordinary ambient representative). Each negative-log gradient in direction \(y\) is \(1-r_i'/(x^\top r')\le1\). The barrier contributes exactly \(\lambda(d-X)\); the retained log terms contribute at most \(2T^2\). The volume derivative is a nonnegative weighted sum of row derivatives, with total weight \(d-1\) by the trace of \(H^{-1}H\). Therefore
\[
 \nabla F(x)y\le \lambda(d-X)+2T^2+\mu(d-1)+2A_*.
\]
At the same time \(\|y\|_H\le\sqrt{\lambda}(X+\sqrt d)+2T(1+1/a)\), by bounding the squared relative gains in the coordinate and retained terms separately. Since \(-\|y\|_H\le\nabla F(x)y\), collecting the \(X\)-terms gives \(X<P\) with the stated constants. Throughout the simplex with floor \(1/P\) the tangent metric has Euclidean operator norm at most \(\lambda P^2+2T^2/a^2<P^3\).

### Error propagation without an exact minimizer

Suppose the current analytical residual is \(e\le1/4\). The exact mathematical step from the actual state has post-update gradient norm \(b<1/2\) before displacement. Its endpoint \(z\) is interior with residual at most \(b/16\), by the single-step proof. The margin lemma applies to \(z\). In the affine chart the slope error is at most \(T\sqrt d/N\) in Euclidean norm. The embedding \(U_0 y=(y,-\sum y_i)\) has smallest singular value one. Consequently its dual physical norm is at most the same bound. Since \(H_+\succeq\lambda I\) in physical tangent coordinates, the erroneous solve displaces the endpoint from \(z\) in physical Euclidean distance by at most \(T\sqrt d/(\lambda N)\). Grid rounding adds at most \(d/N\). Their sum is at most \(2Td/N<1/(2P)\).

Along this rounding perturbation the floor is at least \(1/(2P)\). Hence \(\|H\|\le4\lambda P^2+2T^2/a^2<P^3\) and \(\|\nabla^2F\|\le2P^3\). Every old relative gain changes from its value at \(z\) by at most \(\xi=2PTd/N\), using the coordinate relative-gain bound. The dual norm of the old gradient in the new metric increases by at most \(1+\xi\). For the gradient difference use the Euclidean Hessian bound and \(H\succeq\lambda I\). Thus the actual next residual satisfies
\[
 e'\le(1+\xi)b/16+4P^3Td/N \le b/16+\tau,\quad \tau=1/(100T).
\]
This closes the interior induction even for coin paths with a success every round. At a reset \(e'=0\).

Now \(4(e')^2\le b^2/32+8\tau^2\). With \(b^2\le3e^2+3v^2/2\), \(\mathbb E v^2\le17s/8\) and the old expected volume credit at least \(4s\), the expected increment plus \(4(e')^2\) is at most \(4e^2-s/2+8\tau^2\). The restart charge is at most \((s+1/T)/2\). Summation adds only \(8T\tau^2\) to the previous cost allowances. All comparator calculations apply to the analytical unbiased potential; rounding enters through the certified residual and does not require unbiased rounding.

### Size of rational operations

The grid parameters take \(O(\log(dT))\) bits. Buffered returns cost polynomially many bits per row since a sum of \(d\) rationals can be formed over a common denominator with \(O(d b_{\rm in}+\log d)\) bits before the horizon scaling. The stored affine slope magnitude is at most a polynomial in \(d,T\) by the buffer bound, plus the accumulated rounding error. All retained weights are at most \(2T\) with \(O(\log T)\) bits. Rebuild each metric and its gradient from at most \(M+d\) such rows at the grid point. Common denominators for polynomially many products of polynomial-bit entries retain polynomial bit length (sum the individual bit lengths). After clearing denominators, Hadamard's determinant bound controls all minors by polynomial bit length, and fraction-free elimination computes the solve in polynomial bit time. Compute each row leverage using the same inverse, form the volume gradient, then perform the one direction solve. These operations have fixed algebraic depth apart from sums and linear solves, and are restarted from the bounded representation every round. No exact logarithm, Cholesky square root or transcendental comparison is required for trading. Uniform is used when \(d>T\) or \(T=1\). No claim of an optimal exponent in the bit model is intended.
