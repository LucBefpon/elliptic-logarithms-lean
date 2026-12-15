#import "common.typ": *
#let ind = math.bb([1])
#let conj = math.op("conj")
#let diag = math.op("diag")

= An alternative finite reduction to bilinear phases <corr>

Here is a second way to reach the sharp-sum bound. This section and @lat-mask are independent of the preceding proof. In particular the formal proof of @num does not use the reduction below.

An unpublished precursor in the supplied research notes, #emph[Quadratic sums from bilinear Gaussian sums by tracking the complex phase] (§§2–4), already uses polarization by parity, ratios of correlations and a chain of halved Gaussian widths. It follows a large child towards a single lattice point. A similar one-branch argument for Gaussian sums appears in #prior("ZhangChinese", loc: "Appendix A.2"). We retain the phase identity. Here every query has two finite boxes, the changes of scale use finite convolutions, and we select reference sums by the conditional second moments of low-bit twists. This gives explicit control of the queries even when the requested sum vanishes.

The difficulty with a correlation is the loss of phase. A sum times its conjugate has an easier phase polynomial after changing variables, but even an exact square modulus can leave a full circle of answers. We use *different* factors and carry the phase from an initial point mass. We choose the intermediate factors deterministically, keeping them away from zero. Only the final factor is allowed to vanish.

== Numerical hypothesis and conclusion <corr-oracle>

For positive integers $h<=n$, set $B_* = 2^ceil(n/h)$. A bilinear query has two blocks of $h$ integer intervals in $[0,B_*)$ and a dyadic $h times h$ matrix $D$ with entries in $[0,1)$. Write $cal(U),cal(V)$ for the two boxes. The query requests an approximation to
$
 sum_(i in cal(U),j in cal(V)) e(i^T D j), quad e(t)=exp(2pi i t).
$
We use the following numerical hypothesis. For $n>=4$ and entries with at most $n$ fractional bits, this sum can be returned to absolute complex error $2^(-40n)$ with polynomial output bit length, using deterministic time $n^(O(h))$ and polynomial space in $n$.

This is the numerical case of #prior("Zhang", loc: "Prop. 4.1") with the parameter called $b$ there equal to $2n$ and linear coefficient zero. Indeed the dimension there is $2h$, and its time bound
$
 2^(O(h)) "poly"(n) (log_2 B_* + log_2 mu)^(2h)
 (sqrt(2h)+sqrt(lambda/(2h)))^(2h),
$
with $mu=128(2n+1)$ and $lambda=2n+2h ceil(log_2 mu)$, is $n^(O(h))$. The words “as above” in the statement deserve attention. The preceding application in that paper uses tables of finite-field logarithms. We require the numerical generality of its proof in §§5–7 and Appendix A. The window argument uses only the side bound and modulus one. The lattice and shift use bounded rational entries of polynomial bit length. The block triangular construction remains invertible for singular $D$. The integral step uses the separation of the two blocks, and the output is available on a grid with $128 lambda$ fractional bits. No representation of an arbitrary matrix by those finite-field logarithms is being assumed. An oracle guaranteed only on tables arising from that application would be insufficient.

#theorem[Finite reduction][
The numerical hypothesis implies the bound of @num, including the complex absolute error, with bilinear block size $h=r+1$ and $n=O(L^2)$. The reduction permits adaptive queries.
]

Here $r$ is the dimension and $L$ the charged size in @num. Put
$
 H=L+32, quad R=H^2, quad J=20R, quad n=4J, quad
 epsilon=2^(-10R), quad eta=2^(-2J).
$
We have $r,t,sum_i ceil(log_2 B_i)<=L$, using the binary representation of the positive lengths. The inequalities
$
 16J, 32J+1, 1+2J L <=41H^3 <=2^H
$
follow by substitution and the increase of $2^H/H^3$ for integers $H>=32$. All interval lengths used below are at most $2^(H+L)$. The actual indices in the oracle are nonnegative and below $2^(2H)$, including the fixed coordinate. They fit the bilinear cap since $2H h<=4J$, using $h<=L+1$. For $r=0$ use a single matrix entry $c$ with both variables fixed at one, with the reduction and rounding specified below. Assume $r>0$ from here on.

== A compact convolution at each scale <corr-windows>

Use integer convolution and write $I_l = ind_([0,l))$, $U_s=I_s/s$, and
$
 W_(s,l,a)(x)=(U_s^(*J) * I_l)(x-a).
$
Here $*J$ in the exponent denotes $J$-fold convolution. A mask has values in $[0,1]$, vanishes off $[a,a+J(s-1)+l)$, and for $1<=l<=J s$ has support inside $[a,a+2J s)$. For one axis of origin $a$ and length $B$, start at $s_0=2^ceil(log_2 B)$ with $W_(s_0,B,a)$. Add the differences for successively halved scales down to $s=1$,
$
 W_(s,B,a)-W_(2s,B,a)
  = 2^(-J) sum_(j=1)^J binom(J,j)
      (W_(s,j s,a)-W_(s,j s,a+B)).
$ <corr-telescope>
Indeed $U_(2s)=U_s*(delta_0+delta_s)/2$, with $delta_j$ the unit mass at $j$. Subtracting a translate by $j s$ of a length-$B$ interval gives the difference of two length-$j s$ intervals at the endpoints. This is just subtraction of four half-line indicators, so overlap causes no exception. The binomial expansion gives @corr-telescope. Its left-hand masks are allowed to have $B>J s$. All masks actually used on the right, and the initial one, satisfy the short support condition.

Since $U_1=delta_0$, the final mask is the desired interval. Expand independently in each coordinate. There are at most $(1+2J L)^r<=2^R$ terms, each with a signed dyadic coefficient of modulus at most one and denominator dividing $2^(J r)$. It suffices to evaluate weighted sums
$
 S=sum_(x in ZZ^r) W(x) e(Q(x)+alpha^T x+gamma), quad
 Q(x)=1/2 x^T A x, quad W(x)=product_i W_(s_i,l_i,a_i)(x_i).
$
The scales are powers of two with $sum_i log_2 s_i<=L$. For the targets $alpha=v$ and $gamma=c$. The use of other twists $alpha$ below will be essential.

== A correlation on two rectangular blocks <corr-transform>

Let $T$ be another such sum with the same $A$, parameters $s'_i,l'_i,a'_i,beta,gamma'$, and
$s_i/2<=s'_i<=2s_i$. We claim that the frequency expansion below computes $S overline(T)$ to absolute error $epsilon$. We also allow the double sum to be restricted by $m_i ∣ x_i-y_i$, for given powers of two $m_i$ of polynomial bit length. In that case its value need not be a product.

Put $u=x+y$ and $z=x-y$. Symmetry gives
$
 Q(x)-Q(y)=1/2 u^T A z.
$
Suppressing the axis index, let $X=2J s$ and $Y=2J s'$. Enclose the transformed support in the product of the two integer intervals
$
 0<=u-a-a'<=X+Y-2, quad 1-Y<=z-a+a'<=X-1.
$
Impose $u equiv z mod 2$ and $m ∣ z$. Each parity choice gives separate progressions in the two blocks. For $m=1$ both steps are two. For $m>1$ only even parity survives, with steps two and $m$ respectively. Compute progression endpoints and counts by integer division. For instance the first term of residue $u_*$ modulo $q_*$ at or above $l_*$ is $l_*+((u_*-l_*) mod q_*)$. Pass the resulting intervals by endpoints and omit empty progressions. The inverse pair $x=(u+z)/2$, $y=(u-z)/2$ is integral and unique. Although the rectangle may contain extra points, there
$
 (1-Y)/2<= x-a <= X+(Y-3)/2.
$
In particular $-2J s<=x-a<=4J s$ and the corresponding bound holds for $y-a'$ with $s'$. On this rectangle periodizing a mask with period $P_s=16J s$ changes no value, including at the extra points.

Expand the periodized mask in the characters $e(k x/P_s)$, using one representative of each residue in $(-P_s/2,P_s/2]$. Its coefficient is
$
 w_k=frac(1,P_s) lr( sum_(j=0)^(l-1) e(-k(a+j)/P_s))
     lr( frac(1,s) sum_(j=0)^(s-1) e(-k j/P_s))^J .
$
This follows from the finite geometric sum and convolution. For $k!=0$ the factor inside the power has modulus at most $P_s/(2s abs(k))$ by $abs(sin(pi k/P_s))>=2 abs(k)/P_s$. Keep only $abs(k)<=16J$. Each omitted coefficient has modulus at most $2^(-J)$, giving pointwise error $P_s 2^(-J)$. At the shortest scale the entire set of representatives is retained. Including both signs of $P_s/2$ would be incorrect. Iterate over the integer interval with endpoints $max(1-P_s/2,-16J)$ and $min(P_s/2,16J)$ directly. Filtering all $P_s$ residues could take exponential time even in one dimension.

Each retained combination adds only linear terms in $x,y$, hence only linear terms in $u,z$. Incorporate those frequencies into $alpha,beta$ and put $g=alpha-beta$, $j=alpha+beta$, $c_*=gamma-gamma'$. Write the progressions as $u=u_0+U i$, $z=z_0+V j'$ with $U,V$ diagonal, and $i,j'$ starting at zero. With one last coordinate fixed to one on each side, the matrix is
$
 frac(1,2) mat(
   U^T A V, U^T (A z_0+g);
   (u_0^T A+j^T)V, u_0^T A z_0 + g^T u_0 + j^T z_0 + 2c_*
 ).
$
Indeed its phase is $(u^T A z + g^T u + j^T z)/2+c_*$. Reduce entries modulo one *at this point*, since the indices are integers. Reducing the original diagonal modulo one would lose a possible half turn. A one-dimensional geometric sum also fits this format, by taking one varying coordinate and fixing unused ones to zero.


== Accuracy of the correlation <corr-error>

We give the bit budget since the number of retained modes is allowed to grow with dimension. The periods satisfy
$
 product_i P_(s_i) <= 2^(r H+L) <= 2^R,
$
and similarly for the second factor. The two new intervals on any axis each have length $X+Y-1<=6J s$. Thus a progression index is below $2^R$ and each of the two enclosing boxes has volume at most $2^R$. All parity choices together contain at most $2^(2R)$ lattice points.

First compute every required *unweighted* sum, including those in the coefficients, to absolute error $eta$. Take the fractional part of each entry of the padded matrix and truncate it to $3J$ fractional bits. Since $abs(e(a)-e(b))<=2pi abs(a-b)$, the error after summation is at most
$
 2pi h^2 2^(4R-3J)<eta/2 .
$
Indeed both indices of each monomial have magnitude at most $2^R$, and the point count is at most $2^(2R)$. Removing integral parts preserves the phase on integer vectors, and truncation changes each entry by less than $2^(-3J)$. The bilinear hypothesis permits this many denominator bits. Its own error plus rounding the output components to $2J+2$ fractional bits is below $eta/2$.

Both normalized sums making up $w_k$ have modulus at most one. Divide by $P_s$ and $s$ exactly as rationals. Powering and multiplying the approximations changes the product by at most $(J+1)(1+eta)^J eta <= 2(J+1) eta$. Round its components to $J+2$ fractional bits. The result is within $2^(-J)$ in modulus of the true coefficient. This argument never treats $P_s$ as a power of two.

Truncating each mask changes its value by at most $2^(R-J)$, so the truncated value has modulus below two. By telescoping a product of $2r$ factors the total truncation error in the correlation is at most
$
 2^(2R) (2r) 2^(2r-1) 2^(R-J) <= 2^(4R-J).
$
Including all parity choices there are at most $2^r (32J+1)^(2r)<=2^(3R)$ terms after frequency expansion. Each exact bilinear sum has modulus at most $2^(2R)$ and each approximated coefficient has modulus at most two. Again telescoping, the additional numerical error is at most
$
 2^(3R) (2^(2R)(2r)2^(2r)2^(-J) + 2^(2r)eta).
$
The two bounds add to less than $2^(7R-J)<epsilon$, using $r<=L$, $R=(L+32)^2$ and $J=20R$. Products and sums of the rounded numbers can be formed exactly with a common binary denominator of exponent $2r(J+2)+2J+2$.

== Choosing a nonvanishing reference <corr-reference>

At a vector of scales choose $W_(s,J s,0)$ for $s>1$ and the point mass $W_(1,1,0)$ at $s=1$. The weight on every axis is one at $J(s-1)$, since the full support of $U_s^(*J)$ contributes there. Use constant phase zero and twists $alpha_i=k_i/M_i$, where $M_i$ is the least power of two at least $2J s_i$, and $0<=k_i<M_i$. Let $S(k)$ denote the resulting weighted sum. On its support reduction modulo the $M_i$ is injective. Orthogonality gives
$
 frac(1,product_i M_i) sum_k abs(S(k))^2
 = sum_x W(x)^2 >= 1.
$
Enumerating this grid is unnecessary and could exceed the time allowance.

Fix $r_i$ low bits of $k_i$ so that $k_i equiv b_i mod 2^(r_i)$ with $0<=b_i<2^(r_i)$. In $abs(S(k))^2$ the twist at a pair $x,y$ is $e(sum_i k_i z_i/M_i)$, where $z=x-y$. In each coordinate, averaging over the remaining $M_i/2^(r_i)$ possible completions gives exactly
$
 e(b_i z_i/M_i) ind_((M_i/2^(r_i)) ∣ z_i).
$
Hence the conditional mean is a *single restricted correlation* of the type just evaluated. This includes both a fully specified coordinate and one with no bits selected yet.

Choose the next low bit, in a fixed coordinate order, by evaluating the two child means to error $epsilon$ and taking the larger approximate real part, preferring zero on a tie. The true means average to the parent, so the loss from the better child is at most $2epsilon$. The loss from the parent is at most $epsilon$, since half the gap between the true children is sacrificed if the comparison errs. There are at most $R$ decisions because $M_i<=P_(s_i)$. The final reference satisfies
$
 abs(S(k))^2 >= 1-R epsilon >= 3/4.
$

== Returning the phase <corr-phase>

#proof[
For each target, start at the vector of unit scales with the point mass at zero, obtaining $S_0=1$. At round $j$ take each scale to be $min(2^j,s_i)$, where $s_i$ is its target. Use rounds $1,dots,L$, choosing a reference as above at each round. Once all scales are reached one may omit any remaining repetitions. Append the target itself, with its full original twist and constant, and denote the sequence by $S_0,dots,S_a$. The sum of the individual doubling counts is at most $L$, and $1<=a<=L+1$. Every pair of consecutive scale vectors is comparable.

Obtain $C_j=S_j overline(S_(j-1))$ for $1<=j<=a$ and $D_j=abs(S_j)^2$ for $1<=j<a$ to error $epsilon$. One may retain both components of the approximation to $D_j$, even though its true value is real. Then
$
 S_a=C_a product_(1<=j<a) frac(C_j,D_j),
 quad frac(C_j,D_j)=frac(overline(S_(j-1)),overline(S_j)).
$
The identity holds unchanged for $a=1$ or a vanishing target. For $j<a$ both $abs(C_j)$ and $D_j$ are at least $3/4$. Thus an approximated ratio has relative error at most
$
 frac(8epsilon/3,1-4epsilon/3)<=4epsilon.
$
The product has relative error at most $exp(4a epsilon)-1<=8a epsilon$, by expansion or the triangle inequality. Its exact modulus is $1/abs(S_(a-1))<=2$, and that of the approximation is at most four. Multiplying the last approximate correlation gives absolute error at most $4epsilon+8a epsilon abs(S_a)$, which is bounded by $(4+8a 2^R)epsilon$. Round the result on a common grid of $10R$ fractional bits. On streaming the outer expansion, the total error is at most
$
 2^R(5+8a 2^R)epsilon <= 2^(3R)epsilon <= 2^(-t).
$

All the scaled origins, steps, indices and matrix entries have polynomial bit length, since the rational operations creating a matrix use polynomially many additions of polynomial-size products. The coefficient powers, binomial factors and at most $L+1$ divisions of the phase recovery can be formed exactly on polynomial-size rational data before rounding. Bound the two potentially long accumulations using the common denominator for correlations and the denominator $2^(10R+J r)$ for the outer sum. Their numerators also have polynomial bit length by the term counts and magnitude bounds. The counters need polynomially many bits. A current reference and its predecessor suffice. Each loop over an exponential family has $L^(O(r+1))$ iterations, and the number of nested loops of this kind is fixed. The bilinear cap and precision fit $n=4J$ throughout. This proves the time and space bounds. If needed, placing the fixed finite number of work tapes on parallel tracks and sweeping the active interval for each step costs a polynomial factor in space and preserves both estimates.
]

== An explicit adaptive query bound <corr-count>

For clarity, suppose the only charged instructions are calls to the numerical oracle. A call specifies both boxes and the matrix, and its response is a pair of rationals. The instructions for subsequent calls may depend on the responses. Every branch must respect the box and precision restrictions. Empty queries may be answered locally with zero. Use a fixed oracle function and a fixed rule for ties, so recomputation at identical arguments returns the same reference.

#prop[Number of bilinear queries][
For the same input, a decision tree of depth at most $L^(88(r+1))$ suffices. This counts recomputation. It does not charge local arithmetic.
]

#proof[
An estimate of one correlation uses at most
$
 N_0 = (32J+1)^(2r)(4r+2^r)
$
calls. Indeed each pair of retained frequency vectors requires at most two geometric sums for each of $2r$ coefficients, and one padded phase query per parity vector. The oracle is always invoked after truncating the fractional part of each rational matrix entry to $3J$ bits. Even when the estimate will be zero we allow the whole cost.

Given a vector of scales, choosing a reference takes at most $2R N_0$ calls. Thus obtaining any required correlation, recomputing both references, takes at most $(4R+1)N_0$. The formula in @corr-phase uses at most $1+2L$ of these, including the denominators. Multiplying by the number of signed terms gives
$
 (1+2J L)^r (1+2L)(4R+1) N_0.
$
These upper bounds apply down every branch. Specifically, the reference rule reads two real components, compares, and continues with one more low bit fixed. The remaining bound is independent of the comparison result. This count allows the full reference charge even for the initial point mass and the already specified target.

For $L>=2$ we have $H<=L^6$, $R<=L^12$, $J<=L^17$, $32J+1<=L^23$, $1+2J L<=L^20$. Set $T=L^(r+1)$. Then $r<=L<=T$, $2^r<=T$, and $N_0<=T^50$ since $4r+2^r<=T^4$. Also $1+2L<=T^3$ and $4R+1<=T^15$. The product is at most $T^(20+3+15+50)=T^88$.
]

*Lean correspondence.* The numerical implication is #raw("Correlation.Reduction.finite_reduction") in #raw("CorrTheorem"). The type #raw("DyadicOracle") in #raw("CorrPolarDyadic") requires accuracy only on the common grid just described. #raw("CorrExistence") proves consistency of this requirement by exact rounding, with no cost claim. #raw("CorrAccess") defines the decision tree, #raw("CorrAccessEstimate") handles one correlation, and #raw("CorrCount") proves #raw("query_bound"). This additional method has an informal analysis of local bit time and workspace. The separate direct proof of the sharp-sum theorem already includes these costs in Lean.

The nonlinear divisions and the choices based on earlier queries explain why this construction lies outside @lat-mask. It supplies an alternative proof under a precise numerical hypothesis. The direct machine theorem in @num requires no such hypothesis.
