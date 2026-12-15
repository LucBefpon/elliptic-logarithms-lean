#import "common.typ": *
#let bits = math.op("bits")
#let isqrt = math.op("isqrt")
#let arg = math.op("Arg")

= Certified evaluation of a quadratic box sum <num>

We now give all precision choices. A precision $u in NN$ means an absolute error of at most $epsilon_u=2^(-u)$, in complex modulus when the output is complex. The preceding two sections dealt with approximation in the domain and an exact transformation of the resulting complete sums. It remains to handle the multiplier, compute the retained summands, and add them using short registers. An estimate relative to the sum could be meaningless in cases of exact cancellation.

#theorem[Sharp quadratic sums at arbitrary absolute precision][
Let $cal(R)=product_(i=1)^r [a_i,a_i+B_i) inter ZZ^r$ with integral $a_i$ and positive integral $B_i$. For any symmetric $A in QQ^(r times r)$, $v in QQ^r$, $c in QQ$, and precision $t in NN$, a deterministic procedure returns a pair $z_1,z_2 in QQ$ such that
$
 abs(sum_(x in cal(R)) e(1/2 x^T A x + v^T x + c)-(z_1+i z_2))<=2^(-t).
$ <num-accuracy>
Write $L$ for two plus $t$ plus the binary input length, including the code of $t$. One finite machine works for all such inputs in $L^(O(r+1))$ steps and $L^(O(1))$ space. The exponent in the space bound is absolute.
]

The input consists, in order, of the naturals $r,t$, the matrix as a list of rational rows, the rational vector $v$, the rational constant $c$, the list of signed origins and the list of side lengths. The last list also uses the signed encoding, even though its entries are positive. Pair the two final lists, then adjoin preceding entries on the left. Write a signed integer $z$ by the pair $(max(z,0),max(-z,0))$ and a rational by its signed numerator and positive denominator in lowest terms. Use the pair and list convention of @wire-grammar, with rationals and signed integers replacing the entries of a list as appropriate. The output uses the same conventions. Thus both encodings are injective and $r<=L$. The precision enters $L$ by *value*, even though the request is written in binary.

Subtract $2floor(A_(j k)/2)$ from each entry $A_(j k)$. This preserves symmetry and leaves the entries in $[0,2)$. The phase in turns changes by the integer $-sum_(j,k) x_j floor(A_(j k)/2)x_k$ for each lattice point. It suffices to compute real parts twice, at constants $c$ and $c-1/4$, since $Re(-i z)=Im z$.

== The multiplier as one signed square root <num-root>

The product $alpha$ of @lat-gain uses the individual principal square roots of the reciprocal pivots $z$. All have $Re z>0$. We can represent the product by a bit $sigma$ and a single nonzero complex rational $p$, with value $(-1)^sigma sqrt(p)$. Start at $(0,1)$. On appending $z$, replace $p$ by $p z$, toggling the bit just when one of the following tests on the old $p$ holds,
$
 Im p >= 0, quad Im z >= 0, quad Im(p z)<0, \
 Im p < 0, quad Im z < 0, quad Im(p z)>=0 .
$ <num-cut>
Indeed, with the convention $-pi<arg p<=pi$, the sign of the argument is nonnegative precisely when the imaginary part is nonnegative. Let $theta=arg p+arg z$. It lies strictly between $-2pi$ and $2pi$. If $theta>pi$ both summands are positive and the resulting argument is negative. Conversely when both are nonnegative, a negative resulting argument requires $theta>pi$. For negative summands the corresponding crossing occurs exactly at $theta<=-pi$. With opposite signs there is no crossing. Subtracting or adding $2pi$ before halving the argument changes the sign of the root. These are rational sign tests performed *before* rounding. Four copies of $1+i$ and four copies of $1-i$ both have product $-4$, but their respective products of principal roots are $2i$ and $-2i$.

There is no height loss from accumulating $p$ this way. If each factor has component magnitudes and a common denominator at most $2^a$, then after $j$ factors these quantities are at most $2^(j(a+1))$. Indeed the denominators multiply, and the two component numerators before division each result from a sum or difference of two products. Bounding numerator magnitudes by the product of the denominator and the value bound suffices. The list length and $a$ are polynomially bounded by @lat-heights.

To compute the root at precision $u$, put
$
 D_l (x)=2^(-l) isqrt lr((max(0,floor(2^(2l)x)))) ,
$
where $isqrt$ is the integer square root rounded down. The value lies below or at $sqrt(max(0,x))$ and differs from it by at most $epsilon_l$, by the two adjacent integer squares. The clipped square-root function changes by at most $sqrt(abs(x-y))$ between $x$ and $y$. For $x>=y>=0$ this follows from squaring the difference of the two roots, and clipping does not increase the distance between the inputs. Write $p=x+i y$, $l=u+2$ and $h=D_(2l)(x^2+y^2)$. Use the two magnitudes
$
 D_l lr((frac(h+x,2))), quad D_l lr((frac(h-x,2))).
$
Make the second component negative precisely when $y<0$. At $y=0$ the principal root has nonnegative imaginary part. These formulas with $h=abs(p)$ and exact roots follow by squaring the complex root and taking its modulus. Each magnitude incurs error at most $sqrt(epsilon_(2l)/2)+epsilon_l<=2epsilon_l$. The complex error is at most $4epsilon_l=epsilon_u$. Finally apply the bit $sigma$. The proof remains valid if the inner rounding has made an outer radicand slightly negative, or either component is zero.

== Elementary functions of rational arguments <num-elementary>

We give the details needed for a bit bound, using the routines of #prior("ZhangLean", loc: "Constants, Elementary"). All finite-series operations below use exact rational arithmetic.

*The constant $pi$.* Take $N=floor((u+6)/2)$ terms in each of
$
 sum_(j>=0) frac((-1)^j x^(2j+1),2j+1), quad x=1/2,1/3 .
$
Multiply the sum of the two truncations by four, giving $P_u$. The series is the arctangent by integration of the geometric series. The two angles sum to $pi/4$ by the tangent addition rule with positive denominator. The geometric bound on either discarded tail is $2^(-2N)$, so $abs(P_u-pi)<=8 dot 2^(-2N)<=epsilon_(u+2)$. Alternation gives $0<P_u<=4$.

*The exponential.* Suppose $z$ is a complex rational with $abs(z)<=M$ for $M in NN$. Take $N=4M+u+2$ terms beginning with the constant term. The first omitted term has absolute value at most $2^(-N)exp(2abs(z))<=2^(-N)2^(4M)=epsilon_(u+2)$, by considering the corresponding term of the positive series. Subsequent ratios are at most $1/2$, so the tail is at most $epsilon_(u+1)$. If $z$ approximates $x$ with $Re x<=0$ and $abs(z-x)<=epsilon_(u+2)$, then
$
 abs(exp(z)-exp(x))<=exp(abs(z-x))-1<=2abs(z-x)<=epsilon_(u+1).
$
The middle bound follows by convexity on $[0,1]$ and $exp(1)<3$. This gives total error at most $epsilon_u$.

*Damping.* To approximate $exp(-pi q)$ for a rational $q>=0$, return zero when $q>u$. The error is then at most $epsilon_u$. Otherwise put $m=ceil(q)<=u$, let $a$ be the least nonnegative integer with $2^a>=m$, and use $z=-P_(a+u)q$ with $M=4m$. The perturbation is at most $m epsilon_(a+u+2)<=epsilon_(u+2)$. The loop takes at most $17u+2$ terms. An argument of large bit length can have a value far too large to use as a loop bound. The comparison occurs before the series is generated.

*Phase.* To approximate $e(theta)$ at rational $theta$, take $z=2 i P_(u+1)(theta-floor(theta))$ and $M=8$. The perturbation from the reduced imaginary argument is at most $epsilon_(u+2)$. This works also for negative $theta$. The series has $u+34$ terms.

*Inverse root.* For rational $q>0$, the quantity $D_u (1/q)+epsilon_u$ approximates $1/sqrt(q)$ to precision $u$. This rounded-up version is positive. The complex component formulas above use the downward version.

These operations take polynomial bit time and storage in the argument lengths and the requested precision. For example if $B$ is a common denominator of the two components of $z$, the terms through degree $N$ have common denominator $B^N N!$. The sum and every prefix have numerator bit length polynomial in $N$ and the argument lengths, by bounding the sum of absolute values using $N+1$ powers of $max(1,abs(z))$. The arctangent sums admit the corresponding bound with the product of the odd denominators and a power of six. Integer square root can be found by bisection, and reduced fractions by Euclidean division. Intermediate operands in these operations use polynomially many bits.

== Weights and stream truncation <num-stream>

For exact factors of sizes at most $2^a,2^b$ with $a,b>=0$, it suffices to approximate both to precision $u+max(a,b)+2$ to get their product to precision $u$. In fact for individual errors at most $delta<=1$, expansion of the difference gives the bound $(2^a+2^b+1)delta$. If all $r$ true factors have modulus at most one, using precision $u+2r$ per factor suffices by induction on the number of factors, applying the two-factor rule. Intermediate true products are still in the unit disk.

Use this rule on the weights of @grid-index. For one kernel $w_(j s)$ at precision $u$, approximate its Gaussian and its inverse root to precision $u+2$. Both true factors are at most one. For a correction at precision $u$, compute each of the at most $2L_0+1$ kernels to precision $u+bits(2L_0+1)$, where $L_0=2K^2$ is the local window radius in @grid. Subtract the sum from the indicator and divide by $K$. Summing the errors and using $K>=1$ gives the claim. The leading weight $1/K$ is exact. The product $W$ over axes to precision $u$ therefore needs one-axis coefficients to precision $u+2r$. All these internal lists are polynomial in $n,r$, so their exact rational sums and products have polynomial bit length, even using products of denominators.

The two large Cartesian sums require a different rule. For a real sum of at most $2^a$ terms at precision $u$, put $k=a+u+1$. For each term compute a rational $x'$ with error at most $epsilon_k$, then add $floor(2^k x')$ to a signed integer accumulator. Divide by $2^k$ once at the end. The approximation and the floor contribute at most $2epsilon_k$ per term together, giving total error at most $epsilon_u$. This is valid for either sign and arbitrary cancellation. If the true terms have absolute value at most $2^h$, the integer accumulator at any prefix has magnitude at most $2^a(2^(k+h)+2)$. A common fixed denominator prevents the growth that could arise from adding a long sequence of unrelated exact fractions.

== The complete precision budget <num-budget>

For each tile compute the exact data of @lat-reduction. Let $D_0$ be the product of the reduced denominators of the real and imaginary matrix components, the two vectors and the constant in the *initial* packet. Set $g_0=r bits(D_0)$. By @lat-gain the multiplier satisfies $abs(alpha)<=2^(g_0)$. We can choose all precisions using this integer. In the next calculation $u$ is the required precision for the real part of the entire tile, including its weight. Use
$
 s&=g_0+u+1, quad R_s=2(r+1)^2(s+r(4+2r)+1), \
 b_C&=r bits(2R_s+1), quad k=b_C+u+2, quad N=g_0+k+4.
$ <num-budget-form>
The cube in @lat-tail at radius $R_s$ omits absolute mass at most $epsilon_s$ from the transformed packet. After multiplication by $alpha W$ this costs at most $epsilon_(u+1)$. There are $(2R_s+1)^r<=2^(b_C)$ retained points.

At one such point $x$, put $y=x-a_ast$. The two real arguments
$
 q=y^T (Re H_ast)y>=0, quad
 theta=beta_ast^T y+gamma_ast-1/2 y^T (Im H_ast)y
$
are rational and computed exactly. The packet term $exp(-pi q)e(theta)$ is in the unit disk. Approximate the term to precision $N$ by giving the two factors precision $N+2$. Compute the weight $W$ to precision $N$ as well. Their product is accurate to $g_0+k+2$. Use that same precision for $alpha$ by @num-root. A second use of the product rule gives complex accuracy $epsilon_k$ for the weighted, amplified term. Only now take the real part. This accounts for the error of the weight at *each* retained point even if the complete sum is large.

The stream rule at $k=b_C+(u+1)+1$ gives total error at most $epsilon_(u+1)$ on the retained terms. With the reserved tail, the tile has precision $u$. Each true retained term after weighting and amplification is at most $2^(g_0)$ in modulus. The true complete tile is bounded by $2^(g_0)(2^(b_C)+1)$ by the same tail estimate, so one may take $h=1+max_"tiles" (g_0+b_C)$ in the outer accumulator bound. This maximum is needed only in the analysis.

The number of tiles is at most $D^r$ with $D=1+8K^2 J$ from @grid. Put $b_T=r bits(D)$. To achieve precision $v_0$ for the real part of the mixture, run the outer stream rule at $u=b_T+v_0+1$, using this precision for each tile. The distance from the *sharp* real sum is then at most
$
 epsilon_(v_0)+epsilon_(n+8).
$ <num-final-error>

*The standalone theorem.* Set $n=r+bits(sum_i B_i)+t$ and $v_0=t+2$. The last display gives error at most $epsilon_(t+1)$ in each of the real and imaginary components. The sum of the two errors proves @num-accuracy, including the zero-dimensional case.

*The histogram call.* Here $n=r+bits(sum_i B_i)$ and $v_0=6$. Take the floor of sixteen times the real output. The error from sixteen times the exact real sum is bounded by
$
 1+16(2^(-6)+2^(-(n+8)))<=21/16<4 .
$
This proves @laurent-accuracy with room to spare. The signed integer rounding in @laurent-histogram completes the recovery of an exact count.

== Complexity of the standalone algorithm <num-bound>

Each origin and each length has bit length at most $L$. Also $n=O(L)$, since the bit length of a sum of $r$ nonnegative integers is bounded by the maximum of their bit lengths plus $bits(r)+1$. The grid parameters, including the slot count per axis, are polynomial in $L$. Centers and widths have polynomial bit lengths, even at the last level, since $2^J$ has $J+1$ bits. The initial packet has polynomial-length entries, hence so does the product $D_0$ of their denominators. In particular $g_0$ is polynomial in $L$. All integers in @num-budget-form and the two streams have polynomial bit length, and the guard precisions and cube side length are polynomial by *value*.

There are at most $L^(O(r))$ outer iterations and at most $L^(O(r))$ inner iterations for each tile. The reduction costs $(r+1)^(O(r)) L^(O(1))$ per tile. Even if repeated inside the inner sum, the total cost is $L^(O(r+1))$. The exact matrices, the transformation word, the retained term and weight calculations, the two counters and the two signed accumulators together require $L^(O(1))$ bits. These procedures use ordinary finite loops and table operations. The compilation argument below proves the stated machine bounds, including the construction of the loops. This completes the proof of the sharp-sum theorem.

#corollary[Dyadic output and the unhalved convention][
For either $x^T A x$ or $x^T A x/2$ as the quadratic part, the algorithm can return $u/2^k+i w/2^k$ with $u,w in ZZ$ and $k<=L^E$ for an absolute $E$. Nonpositive side lengths are allowed. Fix the convention before choosing the machine.
]

#proof[
First test the signed side lengths, returning zero when any is nonpositive. For the unhalved convention, double the matrix before the reduction modulo two. These operations take polynomial time and space and cause at most a linear increase in input length. Both outer streams have the same dimension, precision and tile count bound. Their common denominator exponent is $b_T+(t+2)+1$, polynomial in $L$ by the preceding estimates. Reduction to lowest terms on output preserves the two dyadic values. For an empty box take $k=0$. The zero-dimensional box has no nonpositive side and contains a single tuple, as required.
]

*Lean correspondence.* #raw("RootProduct") tracks the exact branch. #raw("RootApprox") and the port of #raw("DLog.Elementary") provide rational approximations. #raw("NumericalGuard"), #raw("RationalWeights"), #raw("RationalTerm"), #raw("DyadicStream"), #raw("NumericalCube") and #raw("NumericalTile") prove the error composition. The histogram call is justified by #raw("ECDLP.Numerics.sharp_error") in #raw("NumericalSharp"). #raw("BoxPhase") and #raw("BoxApprox") prove both complex components for arbitrary requested precision. The first-order program and bit bounds are in #raw("BoxProgram"), #raw("BoxRequest"), #raw("BoxScale"), #raw("BoxExecution") and #raw("BoxMachine"), culminating in #raw("ECDLP.BoxSum.quadratic_boxes"). The independent formulation of the corollary is in #raw("SharpDyadic"). Its proof in #raw("SharpDyadicProof") includes the new test, the matrix conversion, the grid bound and both single-tape costs.
