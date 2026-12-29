# Graded returns with deletions to an unknown binary hierarchy

Research note, 2026-12-02. The statements use a known upper horizon T and
unit-cost real arithmetic and comparisons. This note gives a way to remove
the factor d per exceptional return in the restart bound of main.tex.

## Statement

Normalize every row to have maximum one. A valid row either is the indicator
of a nonempty support U, or has two positive values on sets H,L partitioning
U and is zero elsewhere. A set of valid rows is compatible if all specified
sets U,H,L form a laminar family. The children H,L of a graded row are
necessarily the immediate children of U in a binary completion. Let k count
the minimum number of individual rows to delete to obtain compatibility,
including deletion of every invalid row. For D=d+T, there is a deterministic
algorithm using poly(d,log D) worst-round arithmetic operations and storage
(number of real and integer registers) with regret

    (d−1) log D + 2 + 2k log(8dD) + O(1).

The data can contain arbitrarily many distinct price vectors and arbitrarily
small positive contrasts. This is a structural regret guarantee; k may grow
linearly on unrestricted streams. Taking a wealth mixture with the uniform
portfolio handles d>T at cost log 2 over the better guarantee.

## Exact potential with fractional reversals

A descriptor is either a hard support U or a triple (U,{H,L}). Prices are
excluded from the descriptor. Store integer counts and, for each retained
graded descriptor, the *sum of weighted log likelihoods of the local branch
observations* as function values in the univariate oracle below. The ideal
likelihood on the whole simplex is L(x)=∏(x·r_s)^{a_s}, with explanatory
weights a_s in [0,1]. Exponents of rows of any descriptor sum to its integer
count. Set Z=∫L dπ with π the uniform simplex probability measure. Predict
the posterior mean, up to the numerical tolerance specified below.

1. For an invalid row, make no change. For a compatible arrival, append its
   likelihood with exponent one and increment its count.
2. For a valid arrival conflicting with a retained descriptor of count h,
   discard the arrival and scale the conflicting descriptor's stored log
   evidence by (h−1)/h. Decrement its count. Delete the descriptor when
   h=1. Resolve ties deterministically. Compatibility is determined solely
   by whether any pair among the required sets crosses.

The removed factor G is the weighted geometric mean of the old descriptor's
whole-row gains, using weights a_s/h summing to one. In particular
G(x)≥min_i x_i. No historical prices are needed to carry out the scaling.
The integer counters can be coupled to conceptual stacks of observation
indices. Each deletion pairs a fresh round with a distinct old round that
crosses it, regardless of how the real exponents are spread among rows of
the same type. If b invalid rows are skipped and p conflicts are processed,
b+p≤k by disjointness of these witnesses.

For every retained likelihood, let M=∑a_s≤T. For λ=1/D and the uniform
portfolio u, x'=(1−λ)x+λu has each coordinate ≥λ/d and
L(x')≥(1−λ)^M L(x). Changing variables shows that the posterior gives
the contracted simplex mass ≥(1−λ)^{M+d−1}≥1/4 for D≥2. Thus each new
normalized gain and each geometric-mean deleted gain has posterior expectation
at least 1/(4dD). For an insertion the exact portfolio earns Z_new/Z_old.
On a conflict Z_old/Z_new is the new posterior expectation of G.
On an invalid row the normalizer stays fixed. Summing these identities in
logs gives loss relative to log Z_final at most (2p+b) log(4dD).

For all x, L_final(x)≥∏_{t≤T}x·r_t because each normalized factor is at
most one and the retained exponents are in [0,1]. For a maximizer x* of
L_final, the simplex (1−λ)x*+λΔ has volume fraction λ^{d−1} and L there
is at least (1−λ)^M L_final(x*). Hence the support comparison costs at most
(d−1)log D+2. Boundary identities may be read by continuity from the open
simplex; zero exponent factors are omitted.

## Local posterior calculation

Adjoin singletons and root to the retained family. The Dirichlet aggregation
identity gives independent child-mass vectors at each split under π, with
shape parameters given by child sizes. Each support mass factors over its
root path. Each two-price return factors as its support mass times
a p+b(1−p) at its own binary split, where p is its first child's conditional
weight. Thus all posterior splits remain independent, also for fractional
exponents. At a node without a local contrast the branch mean is the ratio
of shape-plus-descendant-count to the sum over children. At a node with
contrasts the scalar conditional density is proportional to

    f(p)=p^A(1−p)^B ∏ (a_s p+b_s(1−p))^{w_s},   0≤p≤1.

Here A,B are nonnegative prior child sizes minus one plus strict-descendant
branch counts, w_s≥0, and the total degree N=A+B+∑w_s≤d+T. Each
soft factor is normalized to max(a_s,b_s)=1. All mass computations concern
univariate functions of current active splits. A tree rebuild, a scan of
the at most 2d−1 supports and at most d−1 soft descriptors, and updating
the tables below take polynomial worst-round time. Changing the family
requires no refitting of the soft evidence at surviving splits. Local axis
orientations are fixed by leaf order.

## Dynamic one-dimensional integration lemma

Given the displayed density with 0≤N≤D, a per-descriptor table of
polylog(D) real numbers suffices for insertion, proportional evidence
withdrawal, and computing its normalized mean to absolute error D^(−6),
all in polylog(D) real arithmetic operations. The table records log
likelihood **values**; it never stores moments of observed price vectors.
The following deliberately loose tolerances simplify its proof.

Set ε=(100D)^(−20). Truncate p to [τ,1−τ], where τ is a negative power of
two in [ε/2,ε]. The supremum F of f satisfies ∫f≥F/(N+1): contract toward
a maximizer m from either endpoint, giving f(p)≥F (p/m)^N on the left and
f(p)≥F ((1−p)/(1−m))^N on the right. The endpoint cases follow from the
nonvanishing side. Thus truncation costs O(Dε) in normalized mass. Also
the maximum on the truncated interval is ≥F(1−2τ)^N by mapping m to
(1−2τ)m+τ. All constants below can use D≥2.

Partition [τ,1/2] into dyadic intervals [a,2a], bisect each, and reflect
the pieces. In piece coordinate y∈[0,1] each affine factor g≥0 at p=0,1
satisfies |dg/dy|/min_piece(g)≤1/2. This follows separately for p and
1−p and then for nonnegative linear combinations. Log f=ℓ is concave, is
D-Lipschitz in y, and its j-th derivative has magnitude ≤D(j−1)!/2^j.
At q+1 equispaced nodes store the weighted sum of soft factor log values.
Append A log p+B log(1−p) at query. Linear updates and proportional
deletions preserve these tables. For q=ceil(log2(4D/ε)), the degree-q
Lagrange interpolant P differs from ℓ by ≤ε on the whole piece, by the
real interpolation remainder and ∏|y−y_i|≤1.

For completeness one may implement table logarithms with arithmetic alone.
All normalized factors on the sampled interval are ≥τ. Scale dyadically
to [1,2] and use the convergent odd atanh series for log z at
(z−1)/(z+1), of modulus ≤1/3; compute log 2 identically. Use entry
error ≤ ε/[4D(2e)^q]. The amplitude of equispaced Lagrange interpolation
is at most (2q)^q/q!≤(2e)^q by summing basis bounds. Thus the interpolation
error stays ≤ε including these evaluations. The required number of terms
is O(log D). The real-RAM argument permits exact arithmetic on the
resulting table entries and polynomial coefficients. No uniform floating
point stability claim is needed.

Find on each piece a point within 1/4 of the maximum of ℓ in log units:
ternary search using P until width ≤ε/D. At a comparison with erroneous
ordering, concavity shows that the discarded third has maximum at most
2ε above the better retained evaluation (the discarded width equals the
distance between the two comparison points). With exact ordering the
maximum is retained. Thus the selected midpoint is within
2ε ceil(log(D/ε)/log(3/2))+ε of the maximum. Let M0 be the largest P at
these approximate maximizers. It differs by ≤1/2 from the truncated global
log maximum. Use the common scale exp(M0) only symbolically.

Set L=ceil(log2(1/ε))+5 and θ=M0−L. Omit any piece whose sampled
maximizer has P≤θ+2. Its scaled density is at most exp(3−L).
On a surviving piece start at that maximizer c. Independently toward each
end, include the whole segment if P(end)≥θ. Otherwise bisect until an
inner point with P≥θ and an outer point with P<θ are within ε in y,
keeping the inner part. True concavity gives ℓ≥θ−ε on the retained interval;
beyond the outer point ℓ≤θ+ε since ℓ(c)>θ+1. The undecided strips have
combined scaled mass O(ε) after multiplying by the original piece lengths
and summing. All other excluded regions have scaled mass O(ε). This
argument does not require P to be concave.

On the kept intervals P−M0∈[−L−2,2]. Evaluate the exponential there by
its degree Q=ceil(16(L+log2(1/ε)+4)) Taylor polynomial in P−M0. Taylor's
remainder and n!≥(n/e)^n give scalar uniform error ≤ε. The error from ℓ−P
costs at most e^2 ε per unit length. The composed polynomial has degree
O(log²D); integrate it and p times it by power coefficients over each kept
interval. Discarded endpoints contribute O(ε) in global scaled units by
the truncated-maximum estimate above. The numerator and denominator both
have additive error O(ε), and the scaled denominator is ≥1/[3(D+1)].
Concretely each of the two integral errors is below 100ε: two boundary
pieces cost at most 6ε, omitted pieces cost less than 2ε, search gaps
cost at most 6ε, and approximating retained integrands costs below 10ε.
Taking the ratio gives error <D^(−6). The number of intervals and searches
is logarithmic and all polynomial degrees, arithmetic, and storage grow
only polylogarithmically. Fixed absolute changes to tolerances are harmless.

Produce leaf weights by multiplying the conditional means down paths,
using complements for opposite children. Clip local approximations to [0,1].
Each leaf absolute error is ≤d D^(−6) by the product telescope. In fact
the L1 error of the entire leaf vector is at most 2d D^(−6): replacing
one binary split moves at most twice its probability error in total
variation norm, and there are at most d−1 replaced splits. Hence on a
normalized row the gain is within 2d D^(−6) of its ideal value. Its ideal
gain is at least 1/(4dD), so the additional summed log cost is O(1):
the relative defect is ≤8 d²/D^5, uniformly <1/2 for d≥2,T≥1. The
slightly looser constant 8dD in the theorem absorbs endpoint cases.

## Relation to the open problem

For arbitrary d this yields the original simultaneous time and regret orders
whenever k=O(d) on structured graded streams with d≤T. Arbitrary multi-level
or persistently conflicting rows can have k=T. The d-independent charge per
failure follows from one common simplex posterior normalizer, unlike
independent restarts of all local binary strategies.

## Exact universal-wealth comparator and the sharp fixed-d coefficient

There is a stronger comparison directly to the full universal portfolio.
The pointwise inequality L_final(x)≥∏_{t≤T}(r_t·x) implies that the
retained normalizer Z_final dominates the universal wealth on **all** rows,
even if some have been discarded. Thus the algorithm loses at most
O(k log D)+O(1) log wealth to the actual prior mixture on the original
stream. Below we replace the uniform simplex prior by Dirichlet(1/2,...,1/2).
The resulting universal portfolio attains the sharp fixed-dimensional
leading worst-case regret coefficient.

**Posterior lower tail.** Fix a coordinate i and condition on the
proportions of the other coordinates. Call x_i=t. Under the retained
fractional posterior its density is proportional to a Beta(1/2,β)
density times a monotone increasing factor, where β=(d−1)/2+M and M≤T is
the total exponent. Indeed each affine factor divided by 1−t is
b_s+a_s t/(1−t) with a_s,b_s≥0. This shows stochastic dominance of
Beta(1/2,β), by comparing integrals below and above a threshold.
For d≥2 we have 1/2≤β≤D, and the beta normalizer is at least
∫_0^{1/(4D)} t^(−1/2)(1−t)^D dt ≥3/(4√D) by Bernoulli's inequality.
The numerator of its CDF at h≤1/(4D) is at most 4√h because
(1−t)^(β−1)≤2 there. For h=1/(2000D), each posterior coordinate is
below h with probability at most 1/4. A fresh normalized return dominates
one coordinate. A deleted geometric mean dominates the minimum of two
coordinates, one fixed coordinate in each child (some old prices maximize
on the left child and others may maximize on the right). A hard descriptor
needs only one coordinate. The union bound therefore gives expectation
at least 1/(4000D) for either factor. Each conflict costs two log(4000D)
and each invalid round at most one such term. These arguments hold
regardless of soft coefficients and fractional shrinkage.

**Singular endpoints in the integration oracle.** Now the exponents A,B
can equal −1/2, but only for a singleton child with no descendant count.
Extract these negative powers into w(p)=p^(−a)(1−p)^(−b) with
a,b in {0,1/2}. The remaining density f is again a log-concave product
of nonnegative powers, of degree ≤D. In the oracle proof truncate and
set ε=(100D)^(−40); run the same interpolation and level search on log f.
The scaled denominator still exceeds 1/[3(D+1)] since w≥1. Its upper-mass
errors are uniform: w(p)≤[p(1−p)]^(−1/2) and its integral is at most π.
Any measurable discarded set of length s has w-mass ≤4√(2s) (split at
1/2 and maximize each contribution at the appropriate endpoint). The
ignored search strips and boundary regions together have total length
≤4ε. Their scaled error is O(√ε), and all parts removed by a log-height
threshold cost O(ε). On a kept interval integrate the exponential
polynomial times a polynomial interpolant for w. For each of p and 1−p
on a piece write it as l(1+v) with l its minimum and 0≤v≤1/2. The
Taylor series of (1+v)^(−1/2) has coefficients of absolute value ≤1,
so degree O(log(1/ε)) gives relative ε error. Approximate the scalar
1/√l to relative ε by arithmetic bisection with l≥τ. Multiplying both
factors gives a polynomial with O(ε) relative error uniformly. All other
quadrature steps and the polynomial arithmetic bounds are the same.
The ratio error is O(D√ε), below (100D)^(−6), which also suffices after
the smaller floor above. This proves poly(d,log D) arithmetic complexity
on every round and poly(d,log D) space in the Jeffreys case.

**Sharp regret.** Let L_T be the full original monomial-positive wealth
polynomial (integer exponents, including all outliers); its integral
under Dirichlet(1/2) is bounded by Z_final from above. For each monomial
of exponents n_i summing to T the Dirichlet integral is
Γ(d/2)/Γ(T+d/2) times ∏(1/2)_{n_i}, with rising factorial notation.
Concavity of log on each [j−1,j] gives
(1/2)_n=∏_{j=1}^n(j−1/2) ≥ (n/e)^n. Its simplex maximum is
∏(n_i/T)^{n_i}. Sum with nonnegative coefficients to see that the ratio
of comparator wealth to full Jeffreys wealth is at most

    B(T,d)=Γ(T+d/2) e^T/[Γ(d/2) T^T].

Consequently regret ≤log B(T,d)+(2p+b)log(4000D)+O(1); the numerical
error can be made at most one by reducing the prescribed tolerance.
Stirling gives log B(T,d)=(d−1)log(T)/2+O_d(1) for fixed d. This is a
sharp leading coefficient for k=0: all sequences of singleton returns
are compatible. For fixed d choose all count vectors in a compact
interior box of the simplex, numbering Ω_d(T^{d−1}). The sum of the best
comparator's wealth over words having any one such count vector is
Ω_d(T^{−(d−1)/2}) by Stirling for its multinomial probability at its
empirical frequency. Any deterministic portfolio assigns total wealth
one to the set of all length-T singleton-outcome words. Hence its maximal
wealth ratio over words is Ω_d(T^{(d−1)/2}).

**Numerical check.** Run python check_graded_deletions.py for a binary64
check of the nonsingular oracle on integer-power and fractional examples.
It compares a value table to independent exact beta integrals and direct
quadrature, including a concentrated example with 1,201 categorical counts.
This numerical script is not a formal verification of the general lemma.

## Bit complexity for rational inputs

For inputs with at most b bits per rational numerator and denominator, the
same construction can be implemented with worst-round bit operations
poly(d,b,log D). In particular the repeated withdrawals need not produce
denominators of size exponential in history length. Use dyadic table values
on a common mesh of size at most ε/[16D(2e)^q]. After each insertion or
withdrawal round every changed entry to this mesh. The total error from
rounding and approximate input logarithms per entry is at most
ε/[4(2e)^q], since at most T changes of magnitude-error one mesh unit
occur, and the fractional withdrawal is a contraction. Query-time prior
log values are rounded to the same mesh before multiplication by prior
exponents. Values have magnitude O(D log D), so both integer and fractional
parts have O(log D) bits (the choices above have log(1/ε),q=O(log D)).
Classification and normalization use only rational arithmetic.

All per-piece interpolation nodes are rational (the proof uses equally
spaced nodes). Ternary and bisection query points also have O(log D) bits,
apart from harmless O(log log D) factors from initial grids. Indeed the
lengths and positions during ternary search have denominators dividing
3^s after s steps on the unit interval; binary refinement from a ternary
point only introduces a factor of 2 per step. Keep maxima/levels as exact
rational evaluations of the polynomial. To see that the remaining bit
sizes are controlled, the interpolating polynomial coefficients have a
common denominator dividing 2^B q!, with B the stored fractional precision:
in normalized y, a Lagrange basis has numerator ∏(q y−i) and integer
denominator ±j!(q−j)!. Each numerator coefficient has O(q log(q+1)) bits
before the table-value multiplier. Evaluation at any of the rational
search points increases bit length by O(q log D). Subtracting the selected
global log height introduces its denominator once. In forming the degree-Q
Taylor composition, common denominators divide Q! times the Qth power of
the common coefficient denominator. Numerator bit lengths increase by
O(Q) times the previous bound plus O(Q log(q+Q+1)) bits for convolutions.
Polynomial integration divides coefficients by integers up to qQ+O(q)+1;
use their factorial as a common denominator if convenient. Endpoint weight
approximations in the Jeffreys case use dyadic square-root approximants,
binomial coefficients and dyadic piece endpoints, again with polylog(D)
bits. Adding O(log D) piece integrals multiplies denominators of only
O(log D) polynomial-sized rationals. Finally, multiplying O(d) branch
means along a path increases bit length additively along that path. No such
products are written back into the persistent tables. The atanh-series
preprocessing of a b-bit input rational on [τ,1] uses O(log D) terms and
rational intermediates of size poly(b,log D), then rounds to the mesh.
These bounds also permit exact decisions on tied polynomial comparisons.
This is an existence implementation with conservative precision; the
binary64 diagnostic above uses a different numerical prescription.

**Lean scope.** FractionalDeletion.lean checked successfully with Lean 4.24
and mathlib. The proved steps are proportional withdrawal in log coordinates,
shrinkage of each exponent, and inheritance of a common log-gain lower bound
by a finite normalized geometric mean. The axiom audit of the withdrawal
identity and normalized lower bound lists only propext, Classical.choice
and Quot.sound. The posterior integration and full algorithm are paper proofs.
