# Polynomial first variations at the two-auction Kyle equilibrium

This supplementary calculation tests the differentiated equilibrium equations at the Gaussian linear solution. Their kernel on polynomial strategy perturbations is zero. The argument is independent of the main proof. Infinitesimal rigidity in this class does not establish unrestricted uniqueness or isolation of the equilibrium.

## Base solution and assumptions

Let the fundamental value \(V\) and both noise orders \(U_1,U_2\) be independent standard normals. Write \(y=X_1+U_1\), \(z=X_2+U_2\) for the observed order flows. The prices are the conditional means of \(V\) given \(y\), then \((y,z)\). Each auction pays the insider \(X_i(V-P_i)\). Set

$$
k^3-2k^2-k+1=0,\quad 0<k<1/\sqrt2,\qquad s=\sqrt{1-k^2},\quad
b=k/s,\quad \lambda=ks,\quad A=k^2,\quad B=s^2.
$$

Then \(0<A<B\), \(A+B=1\), \(b\lambda=A\). The linear solution is

$$
X_1=bv,\quad P_1(y)=\lambda y,\quad r=(v-\lambda y)/s,\quad
X_2=r,\quad P_2(y,z)=\lambda y+sz/2.
$$

At fixed \(y\), the conditional law of \(r\) is standard normal. The second-stage continuation payoff is \(H_0(v,y)=(v-\lambda y)^2/(2s)\). The first-stage objective has second derivative \(C=-2\lambda+\lambda^2/s<0\) in the first order \(x\). Its first-order condition at \(x=bv\) is \(1-2b\lambda-\lambda s=0\).

The first variations of \(X_1,X_2\) are \(h(v),u(y,r)\), respectively. Both are finite polynomials, and the coordinate \(r=(v-\lambda y)/s\) stays fixed when taking the variation. Prices vary with both strategies. The result concerns the formal linear system below. Applied to a differentiable equilibrium family, it requires that differentiation can pass through the conditional-density integrals, Gaussian smoothing, the first-order conditions, and the optimized continuation value.

## Last auction

The first-stage posterior score at fixed history is

$$
d(y,r)=(y-bv)h(v)-\mathbb E[(y-bV)h(V)\mid y],\qquad v=\lambda y+sr.
$$

Let \(q(y,z)\) be the final price variation divided by \(s\), and \(Q(y,x)=\mathbb E[q(y,x+U_2)]\). Differentiating the Bayes ratio gives

$$
q(y,z)=\mathbb E[(R-z/2)\{d(y,R)+(z-R)u(y,R)\}\mid R+U_2=z],
$$

with \(R,U_2\) independent standard normals. The last-stage optimality condition and envelope formula yield

$$
u(y,r)=-(1+r\partial_r)Q(y,r),\qquad \dot H(v,y)=-srQ(y,r).
$$

Conditionally \(R\) has mean \(z/2\) and variance \(1/2\). Gaussian integration by parts replaces \(R-z/2\) in the conditional expectation by one half of differentiation of the braces in \(R\). Let \(Q_j(y),u_j(y)\) be the coefficients of \(r^j\) in the degree-\(m\) homogeneous components of \(Q,u\), and \(d_l(y)\) the corresponding coefficients of \(r^l\) in the degree-\((m+1)\) component of \(d\). When there are no higher-degree inputs, smoothing preserves the top degree by substituting \(R=z/2\), then \(z=x\). Thus

$$
2^{j+1}Q_j=(j-1)u_j+(j+1)d_{j+1},\qquad
u_j=-(j+1)Q_j,\qquad Q_j=\frac{(j+1)d_{j+1}}{D_j},\quad D_j=2^{j+1}+j^2-1>0.
$$

For \(h=0\), the highest-degree component of \(u\) must vanish, which implies \(u=0\). For nonzero \(h\) of degree \(n\), the same top-degree argument rules out any \(u\) of degree greater than \(n\).

## First auction

Scale the highest coefficient of \(h\) to one. Differentiating the Bayes price and integrating by parts gives

$$
\dot P_1(y)=\mathbb E[(V-\lambda y)(y-bV)h(V)\mid y]
=B\,\mathbb E[-b h(V)+(y-bV)h'(V)\mid y].
$$

With \(y=bv+U_1\), the first-order condition requires the following polynomial to vanish:

$$
Lh(v)=C h(v)+
\mathbb E[-\dot P_1(y)-bv\,\dot P_1'(y)+\partial_y\dot H(v,y)\mid V=v].
$$

The history derivative holds \(v\) fixed. The two price terms contribute \(F_n=-(n+1)b^n B\lambda^{n-1}(nB-A)\) to the coefficient of \(v^n\). For the continuation term, define

$$
p_j={n\choose j}A^{n-j}B^j\quad(0\le j\le n),\qquad p_{n+1}=0.
$$

Evaluate the highest homogeneous part of the uncentered score along \(y=bv,\ r=svt\). It becomes \(bB(1-t)(A+Bt)^n v^{n+1}\). Centering changes only the term independent of \(r\), which does not enter \(d_{j+1}\). Hence, at \(y=bv,r=sv\), the degree-\(n\) summand \(Q_j(y)r^j\) is

$$
\frac{(j+1)bs}{D_j}(p_{j+1}-p_j)v^n.
$$

In \(\dot H=-srQ\) each summand is proportional to \(y^{n-j}r^{j+1}\). Differentiate at fixed \(v\), using \(\partial_y r=-\lambda/s\), before evaluating at \(y=bv\). The final average over \(U_1\) preserves the leading coefficient. The resulting contribution to \(v^n\) is the sum over \(j\) of

$$
-s\,\frac{j+1}{D_j}\big[(n-j)B-(j+1)A\big](p_{j+1}-p_j).
$$

Since \((n-j)B p_j=(j+1)A p_{j+1}\), this simplifies to

$$
E_n=-sA\sum_{j=0}^{n}\frac{(j+1)^2(p_{j+1}-p_j)^2}{D_j p_j}\le0.
$$

The coefficient of \(v^n\) in \(Lh\) is \(C+F_n+E_n\). For \(n\ge1\), \(nB>A\) and \(F_n<0\). For \(n=0\), \(F_0=\lambda\) and \(C+\lambda=-\lambda(1-k)<0\). Thus the coefficient is strictly negative for every degree, contradicting the first-stage equation. The only polynomial variation satisfying both auctions' equations is \(h=u=0\).

## Independent coefficient checks

* A constant shift \(h=1\) preserves Gaussian posteriors. Direct substitution gives the first-stage residual slope \(-\lambda=-0.4616576160\).
* For \(h(v)=v\), substitute an arbitrary first-order slope \(t\) for \(b\) and solve its final Gaussian auction exactly. The first-stage residual is \(v[1-2t^2/(1+t^2)-t/(1+t^2)^{3/2}]\). Differentiating at \(t=b\) gives \(-1.3216965135v\) in agreement with \(C+F_1+E_1\).
* For \(h(v)=v^2\), a separate numerical calculation evaluated the posterior covariance expression for \(q\) directly. Normal expectations used nodes \(0,\pm\sqrt3\) with weights \(2/3,1/6,1/6\), which integrate all the required Gaussian polynomials exactly. The six coefficients of \(u\) in the basis \(1,y,r,y^2,yr,r^2\) were determined from the last-auction condition at \((0,0),(\pm1,0),(0,\pm1),(1,1)\). They were approximately \((1.2568678143,0,0,-0.4132549450,-0.0526382083,0.3142169536)\). Evaluating the full first-auction residual at \(v=-1,0,1\) gave \((-0.9829571448,0.5418529369,-0.9829571448)\). Its quadratic coefficient is \(-1.5248100817\), agreeing with the closed expression. Centered difference derivatives used step \(10^{-4}\). The sign proof uses exact algebra.
