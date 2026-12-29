# From a scalar matrix path to the saddle volume

## Rounding the stored coefficients

The vertex_penalty theorem derives global nonnegativity directly from entrywise errors and the prescribed diagonal and scalar biases. SaddleRounding.lean treats each earlier error at a vertex after translation to the current dual origin. Along a line its value is \(g+tb+t^2h/2\). Nonnegativity on the full line implies \(b^2\le2gh\), including the flat case \(h=0\). The proof of `accumulated_mixed` applies this inequality to a new line formed by summing the weighted penalties with vertex-dependent speeds. It bounds the square of their mixed derivative after an arbitrary history of translations once the input lines are known to be nonnegative. The module also verifies the scalar terminal-penalty inequality and the loss transfer from rounded to true prices. SaddleHistory and SaddleTransport now prove the recursion for those arrays. The complete strategy of Theorem 5, including the ellipsoid bit bounds, remains a paper proof.

## The observed return and a discarded direction

In the old primal coordinates with \(K(0)=I\), take a differentiable metric path with entrywise derivative \(A\). The new row adds \(\alpha(t)gg^\top\), where \(\alpha(t)=(1-ty)^2/(2+tz)\). In SaddleCredit.lean, the determinant identity reduces the computation to a scalar leverage. Cramer's rule supplies a differentiable local solution of \(K(t)v(t)=g\), since the determinant stays nonzero near the anchor. Differentiating that equation gives \(v'(0)=-Ag\). The resulting theorem about the ordinary determinants is

$$
\left.\frac{d}{dt}\right|_{0}
\frac{\log\det(K(t)+\alpha(t)gg^\top)-\log\det K(t)}{2}
=\frac{(-2y-z/2)\,\|g\|^2-g^\top A g}{2(2+\|g\|^2)} .
$$

The two gradient bounds in SaddleCredit.lean take the directional quadratic-form bounds on \(A\) as inputs. Its leverage theorem takes the gain, directional return and barrier comparison on the solved direction. The paper derives these inputs from the trading state.

For the normalized augmented metric of Theorem 4, SaddleTolerance.lean proves the actual determinant after one normal is dropped. The inputs are \(R+C^\top C=I\) and \(QQ^\top+\nu\nu^\top=I\). The output is \(\det(R+C^\top QQ^\top C)=1-\|C^\top\nu\|^2\). The module checks the scalar volume loss, the constants in its directional bound and the per-round scalar fee. The moving-metric derivative estimate before the scalar bound, the Householder error analysis and the complete positive-tolerance algorithm are proved in the paper.

This note identifies the inputs to the Lean curvature theorem and their meanings in Lemma 2 of the preprint. All derivatives are in the real line parameter at zero.

## The determinant, including singularities away from the trade

`Jet f v a b` records the value of $f$ and its genuine first and second derivatives. It also supplies a local first-derivative witness. For a square matrix path $K$ starting at the identity, eliminate the top pivot. The remaining entries are $K_{ij}-K_{i0}K_{0j}/K_{00}$. At the anchor the removed off-diagonal entries vanish. Consequently the elimination preserves the first derivative of each remaining entry and subtracts $2K'_{i0}K'_{0j}$ from its second derivative. The pivot stays nonzero in a neighborhood of the anchor. Applying this argument to the remaining block proves the identity for the **ordinary determinant** in mathlib,

$$
(\log\det K)''(0)=\sum_i K''_{ii}(0)-\sum_{i,j} K'_{ij}(0)K'_{ji}(0).
$$

This statement works in arbitrary finite dimension and allows singularities outside that neighborhood. `logdet_second` uses row operations and a cofactor expansion to identify the recursively computed pivot product with the determinant.

## A matrix factor and its compressed metric

If $K=Y^\top Y$, put $Q=Y(0)$, $P=Y'(0)$, $C=Y''(0)$. In normalized coordinates $Q^\top Q=I$. The lower bound for $(\log\det K)''$ is twice the sum of $Q_{ki} C_{ki}-P_{ki}^2$. The proof differentiates the entries of $K$ and bounds the symmetric part of $Q^\top P$ using the column contraction for $Q$.

For the portfolio metric, choose the orthonormal primal basis for $K(0)$, whiten the dual coordinates by $M(0)$, and diagonalize the real symmetric relative slope of $M$ in these coordinates. There are two kinds of rows of the resulting factor. The simplex barrier gives $q/(1+st)$. The dual block gives $(q-zt)/(1+st)^{1/2}$. Here $s$ can have either sign and can vary by row. Positivity is only needed locally. The two contributions to $Q_{ki}C_{ki}-P_{ki}^2$ are $q^2s^2$ and $q^2s^2/2-z^2$, respectively.

## Why the coefficient does not depend on dimension

In the notation of the manuscript, the barrier rows of $Q$ equal $\sqrt\lambda B$. The positive effects $P_i=w_iM(0)^{-1/2}M(e_i)M(0)^{-1/2}$ sum to the identity on the dual space. The following identification explains the isometry hypotheses in `normalized_joint_bound`.

Pad the dual velocity $v$ with zeros on the barrier rows. For the $d$ barrier labels extend the effects to the full row space by $\widehat P_i=\operatorname{diag}(\mathbf1_{i=1}I_d,P_i)$. Give every other label zero effect. The extended effects are positive and sum to the identity. Stack their positive square roots into one tall matrix $O$, and label its rows by block. Then $O^\top O=I$. Masking $Ov$ to the rows of label $i$ and multiplying back by $O^\top$ yields exactly $\widehat P_i v$. These are the columns of a matrix $U$. The nonzero rows of $Z=UQ/\sqrt\lambda$ are the mixed derivatives of the dual block in the chosen eigenbasis. Projection contraction now gives $\|Z\|_F^2\le\|v\|^2/\lambda$. The Lean normalized theorem takes the isometries, labels, velocities and slopes as inputs.

The fixed-coordinate change for the local metric is constructed in SaddleWhiten and SaddleMovingMetric. The proof obligation at the trading step now concerns anchor gradients, compression and rounding.

## The actual metric and comparator wealth

SaddleMetric builds the chart Jacobian J, the vertex-weighted M and the ordinary matrix R'' + JᵀM⁻¹J. SaddlePositive proves symmetry and a lower bound by the identity for the vertex matrices from the isometric update and symmetric bounded rounding errors. This gives invertibility of their simplex mixture. SaddleChart proves the terminal enclosure from the actual chart derivative, costs and price floor. SaddleSpectral translates it into a bound on the ordinary log determinant using the spectral theorem.

The entry point is SaddleTrading.epoch_from_payment. Its inputs specify the market and its quantization error, the floors, a sequence of affine vertex updates, symmetric noise matrices, and the orthogonality of the retained columns. For these actual updates the result assumes one saddle estimate, the paid one-step inequality for the infimum over floor portfolios of the supremum over the dual variable. It concludes a multiplicative wealth inequality against every fixed simplex portfolio over every prefix of a known epoch. A zero comparator gain is covered directly by the product inequality. The theorem does not require the user to provide a terminal volume bound, the invertibility of the dual metric or a comparison with the raw history.

The kernel statement has no runtime cost model. The remaining implementation obligations include constructing the rounded basis and saddle point at the stated cost, deriving the payment for that particular update, and summing the epoch schedule.

## A shorter local frame calculation in the stored coordinates

Fix a dual velocity \(k\) and primal directions \(h_j\) orthonormal in the metric \(K\). Set \(a_{ij}=\partial_{h_j}w_i/w_i\), \(M_j'=\sum_i w_i a_{ij}M_i\), and \(u_j=M^{-1}M_j'k\). Positive semidefiniteness at the vertices gives
\[
 0\le\sum_i w_i(u_j-a_{ij}k)^\top M_i(u_j-a_{ij}k)
 =-u_j^\top M u_j+\sum_i w_i a_{ij}^2 k^\top M_i k.
\]
For fixed \(i\), the simplex barrier and the definition of \(K\) imply
\(\lambda|\sum_j y_j a_{ij}|^2\le\sum_j y_j^2\) for every vector \(y\). Testing the inequality on \(y_j=a_{ij}\) yields \(\sum_j a_{ij}^2\le1/\lambda\), also when this row vanishes. Summing the displayed quadratic inequality over \(j\) proves \(\sum_j u_j^\top M u_j\le k^\top M k/\lambda\). This is the frame estimate in Lemma 2 expressed in the actual stored coordinates. It is independent of the auxiliary square-root construction above. SaddleTradingCurvature connects this estimate to the second derivative of the ordinary log determinant in the physical coordinates.


## From curvature to the movement of a portfolio

The old-state joint slope at a numerically accepted trade can be obtained without assuming that a supplied gradient is correct. SaddleBorder factors the determinant of the bordered matrix and derives its logarithmic derivative by replacing columns. SaddleStopping evaluates these formulas on coordinate directions, applies the finite floor-simplex test and the squared dual test, and bounds the old objective along every feasible displacement. This covers a boundary trade and a singular column-replaced matrix. The elimination code, ellipsoid termination and complexity estimates are outside these Lean statements.

SaddleTradingCurvature.joint_curvature and dual_curvature take the actual vertex quadratics, an injective simplex chart, strictly positive portfolio weights of unit sum and the curvature lower bounds on the vertex matrices. Their proofs construct both whitening maps from the spectral theorem. They also apply when one row has been appended and the dual dimension exceeds the primal dimension. The stored_curvature corollary obtains the vertex hypotheses from the market, the retained isometries and the symmetric rounding of the recursive arrays.

SaddleObjectiveLine proves genuine first and second derivative witnesses and bounds the second derivative of the entire saddle objective. In SaddlePhysicalLift.inverse_lift_endpoint, the dual direction is the actual solution \(k=M^{-1}Jh\). If the squared primal radius \(r^2=h^\top K h\) is at most one, the proof obtains
\[
 L(p+h,v+k)\ \ge\ L(p,v)+\left.\frac{d}{dt}L(p+th,v+tk)\right|_{t=0}+0.275r^2 .
\]
It uses the barrier and volume parameters 169 and 32 from the manuscript. The proof derives a bound on each relative weight change along the segment and integrates a uniform \(0.55r^2\) lower bound on the second derivative. A remaining step for the one-round theorem is to estimate the displayed first derivative at the actual saddle after observing the return and choosing the subspace. The extra perturbation from rounding and the optimization oracle also have to be connected to that theorem.
