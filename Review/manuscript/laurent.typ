#import "common.typ": *
#let bits = math.op("bits")
#let rate = math.op("rate")

= From a jet coefficient to one quadratic histogram <laurent>

We construct the subroutine of @recover-request. Fix the prime, the scalar value of the basis variable, the sign branch and one product in the marker expansion. The cost would be prohibitive if we expanded all terms in all theta sums as separate algorithmic cases. Instead, the summation indices of the theta factors will provide further coordinates of a single box. We will enumerate only a bounded number of choices per gate.

== Exponents in the enlarged box <laurent-words>

In this section $J_H=FF_ell [S] \/ (S^(H+1))$, $tau=S V_0$ and $V_0$ is a unit. Retain the notation $c,r,U_i,L_(i j)$ of @geo-gates and @geo-align for the theta constant, inverse scale, unit arguments and ordered lattice factors on the chosen branch. Use the following list of $U=2+m+m^2$ units, with entries indexed by $a$,
$
 (Z_a)_a = (V_0,-1,(U_i)_i,(L_(i j))_(i,j)).
$
Identical values at different places in this list keep their separate indices. Write an exponent vector as $(q,h,u_i,v_(i j))$ with integer entries. On a point of a box its contribution is
$
 S^q V_0^q (-1)^h product_i U_i^(u_i) product_(i,j) L_(i j)^(v_(i j)).
$ <laurent-value>
We will always have $q>=0$ there. Thus exponent vectors combine by addition even in this truncated ring. The remaining entries can have either sign. Put $t(a)=a(a-1)/2$ in the integers. For a vector $p$ on the axes define the following three operations, displaying all four groups of entries,
$
 D(p,k)&=(0,0,0,(k p_i p_j)_(i,j)), \
 F(p,a)&=(t(a),a,((4a-2)p_i)_i,0), \
 G(p,n,h,u)&=(n,h,(u p_i)_i,0).
$
Here $D(p,k)$ is a vector operation, distinct from the integer radix $D$.

*Joins.* For $B_g (v) E_2 (w')$ use four independent integers $a,b',c',d'$ in $[-H-1,H+1]$. The exponent vector is
$
 D(g,2)+D(v,2)+D(w',4)
 +F(v,a)+F(g,b')+F(w',c')+F(w',d').
$
The external scalar is $r^2 c^4$, with a minus sign for the right gate. Use the pairs $(v,w')$ equal to
$
 (z_i-z_j+2g,g), quad (z_i+2g,z_j-g), quad (z_j-2g,z_i+g)
$
for the three join types, respectively. This follows by multiplying the four series for $T$ in @geo-gates. Each one brings a minus sign and the factor $c$. To make the number of choices uniform, take this contribution at choice zero and include three copies of the same box with scalar zero.

*Steps.* For $cal(O)_M (p)$ take
$
 D(p,2(M^2-1)) + G(p,n,h,2(1-M)+4u).
$
The four possibilities for $(n,h,u)$ are precisely the indices in @geo-rectangles. In the central choices $e=0,1$ use
$
 0<=i,j<=H, quad 0<=k<M, quad l'=i+j+e, \
 (n,h,u)=(t(-l'),l',M(i-j)+k).
$
In the remaining two choices use
$
 -H-1<=a<=H+1, quad 1<=s<=H, quad 0<=j<=H, \
 (n,h,u)=(t(a)+t(-s)+s j,a+s,M a+lambda_± (j)),
$
where $lambda_(+)(j)=j$ and $lambda_(-)(j)=-j-1$. The external scalars are $c,c,c,-c$ in that order. Use $s-1$ as the actual coordinate in the two side boxes. Complete all four step boxes by one dummy coordinate of length one at zero. The formula follows by substituting $U_p^4$ in the regular Laurent quotient in @geo-gates. In particular the equality holds also when the quotient would have a vanishing denominator if interpreted as a literal division.

Suppose the product has $a_0$ gates. Fix its $a_0$ choices, append four coordinates per gate to the original $d$ digits, and let $cal(R)$ be the resulting integer box. The digits occur just once. Let $C_*$ be the product of the external scalars. Add the exponent vectors and write their entries as $(E_a (y))_a$, $y in cal(R)$, with $Q(y)$ the first entry. The contribution of these choices to the unscaled sum is
$
 C_* sum_(y in cal(R)) S^(Q(y)) product_a Z_a^(E_a (y)).
$ <laurent-sum>
Indeed the product of the sums has exactly the Cartesian product of the individual index sets, and the scalar factors are independent of $y$. There are at most $2d dot 4^(3d)$ such contributions. Their dimensions $r_0=d+4a_0$ satisfy $r_0<=13d$. Every origin has absolute value at most $H+1$ and every length is between $1$ and $2H+3$, by $H>=max(2^k,2^l,3d)$ from @clear-height and the index bounds in @marker-forms. Here $k=5w+23,l=2w+9$ as earlier.

#lemma[Quadratic and uniform range][
Each $E_a$ is an integer-valued polynomial of total degree at most two on the full integer lattice. On $cal(R)$,
$
 0<=Q(y)<V, quad abs(E_a (y))<V, quad V=(H+4)^11+1 .
$
The same absolute bounds hold at zero, the standard basis vectors and their pairwise sums, including twice any one basis vector.
]

#proof[
The vectors $p,g,v,w'$ are affine in the original digits. Every term in the formulas is a linear combination of affine entries, their products, or $t$ applied to an integral affine expression. The side term $s j$ is nonnegative in the box and the triangular numbers are nonnegative for every integer. This proves the polynomial property and the sign of $Q$ on the box.

For the absolute bounds write $B=H+4$. Each original $z_j$ has all entries of absolute value at most $H$, and those of $g$ have absolute value at most one. At the additional probes all digit coordinates are between zero and two, still valid since $D>2^w>=4$. Each of the four local summation coordinates has absolute value at most $H+1$ on the box and at the probes. A shifted join vector consequently has norm at most $4B$. Its three $D$ contributions have total absolute value in a given entry at most $8(4B)^2$. Its four $F$ contributions each have entries bounded by $24B^2$ since $abs(t(a))<=B^2$ for $abs(a)<=B$. For an odd step, $M<=H$, $abs(l')<=3B$, $abs(s)<=B$ and $abs(u)<=4B^2$. Thus $abs(n)<=9B^2$, $abs(h)<=3B$, and the shifted linear entries are at most $20B^3$. The quadratic scale entries are at most $2B^4$. All these estimates are below $B^10$ for $B>=5$. There are at most $H$ gates, which proves the bounds.
]

== A positive shift of every unit exponent <laurent-shift>

It is important to control both the number of labels and the dimension. Treating the $U$ separate unit exponents as independent histogram keys could give a cost exponential in $U log V$. A single *scalar* label suffices at each nonzero interpolation point.

For each unit $Z_a$ let $P_a$ and $N_a$ be the ordinary degree-at-most-$H$ representatives of $Z_a$ and its inverse in $J_H$. Form the ordinary polynomial $C(S)$ by using the representatives of $r$ and $c$ in the external scalar factors, including their signs. Its degree is at most $6H a_0<=6H^2$. Consider
$
 D_*(S)=C(S) lr((product_a N_a (S)^V))
 sum_(y in cal(R)) S^(Q(y)) product_a P_a (S)^(V+E_a (y)).
$ <laurent-polynomial>
All shifted unit exponents are strictly positive. Compare the nonnegative shift and the exclusion of roots of individual representatives in #prior("ZhangChinese", loc: "§5.2"). Strict positivity permits the use of every nonzero node here. The degree bound is at most
$
 6H^2+U V H+V+2 U V H < D_2 < ell-1.
$
Modulo $S^(H+1)$ this polynomial equals @laurent-sum because $N_a P_a equiv 1$. In particular we use the polynomial representative of the inverse jet. The reciprocal $frac(1,P_a (s))$ at an individual point $s$ need not give $N_a (s)$ and can be undefined.

#prop[Single label][
For $s in FF_ell^times$ a scalar evaluation of @laurent-polynomial needs at most one histogram of an integer-valued quadratic polynomial on $cal(R)$. Its values on the box lie between $0$ and
$
 R_*=(ell-1)V+U(ell-1)(2V) .
$
]

#proof[
If any $P_a (s)=0$, every term of the sum vanishes by strict positivity. Otherwise use the generator $gamma$ and find logarithms $l_*,l_a$ of $s,P_a (s)$ in $[0,ell-1)$ by exhaustive search in the auxiliary field. The sum at $s$ is
$
 sum_(y in cal(R)) gamma^(F(y)), quad
 F(y)=l_* Q(y)+sum_a l_a (V+E_a (y)).
$ <laurent-label>
This is the asserted polynomial and the bounds follow term by term. If $h_j$ is its multiplicity at $j$, the sum is $sum_(j=0)^(R_*) h_j gamma^j$ in the auxiliary field. Multiplying by $C(s) product_a N_a (s)^V$ finishes the evaluation. It suffices to compute the multiplicities consecutively. Only the current count, power and accumulator need be retained. The generator and logarithm searches are polynomial in $ell$ and use no factorization of $ell-1$.
]

The coefficient formula of @geo-access now extracts any requested coefficient $j<=H$ of @laurent-polynomial. Doing this for the short list of products and their choices and adding gives exactly @recover-request. There is no need to test $Q(y)<=H$ inside a box. Large powers disappear on reduction, after the degree-controlled ordinary-polynomial evaluations. The sign unit $-1$ and the unit $V_0$ from the nome are both included in the shift, so no sign restriction or Taylor expansion of a unit logarithm is needed.

== Recovering exact counts from real parts <laurent-histogram>

Let $e(t)=exp(2 pi i t)$ and set $T=2R_*+1$. For $0<=j<=R_*$ define
$
 S_(j,a) = sum_(y in cal(R)) e lr((frac(2a(F(y)-j),T))),
 quad 0<=a<T .
$
The factor of two clears the half-integral coefficients of an integer-valued quadratic. Since $abs(2(F(y)-j))<T$ on the box, the inner geometric sum over $a$ is $T$ for $F(y)=j$ and zero otherwise. Hence
$
 sum_(a=0)^(T-1) Re S_(j,a)=T h_j .
$
Only *absolute* accuracy is needed, including at every near-zero sum. Suppose a routine returns an integer $n_(j,a)$ with
$
 abs(n_(j,a)-16 Re S_(j,a))<=4 .
$ <laurent-accuracy>
Let $L_j$ be the sum of these signed integers over the $T$ frequencies. Then $abs(L_j-16T h_j)<=4T$, and therefore
$
 h_j=floor(frac(2L_j+16T,32T)).
$
Partial sums and $L_j$ itself can be negative. The final numerator is at least $8T$ by the error bound, and Euclidean floor division gives the displayed answer. Every partial sum before rounding has absolute value at most $T(16 abs(cal(R))+4)$. Even though $abs(cal(R))$ can be large, its bit length is at most $1+r_0 bits(2H+3)$. The integer accumulator is consequently of polynomial length in $b$.

== Forming the rational table <laurent-phase>

The input to the numerical procedure will be a symmetric matrix, a vector and a constant. We explain how to form them exactly from evaluations at a polynomial number of probes. For an integral polynomial function $f$ of degree at most two on integer vectors, allowing rational coefficients, write
$
 D_f (x,y) &= f(x+y)-f(x)-f(y)+f(0), \
 L_f (x) &= 2(f(x)-f(0))-D_f (x,x) .
$
The first is symmetric and biadditive, by expansion on each monomial. The second is additive by substitution. Both are integral on integer arguments. For the standard vectors $u_i$ put $M_(i j)=D_f (u_i,u_j)$ and $l_i=L_f (u_i)$. Expanding $D_f (y,y)$ and $L_f (y)$ in this basis proves
$
 2f(y)= y^T M y+l^T y+2f(0).
$
In this identity apply $f(y)=a(F(y)-j)$. The formulas for $F$ are evaluated over the integers, including at the probes outside the rectangle. No exponent is clamped to be positive at these probes. For the least nonnegative residue $[s]_T$ set
$
 A_(i j) = frac(2[M_(i j)]_T,T), quad
 v_i=frac([l_i]_T,T), quad c=frac([2f(0)]_T,T).
$ <laurent-table>
Consequently $0<=A_(i j)<2$, $A=A^T$, $0<=v_i,c<1$ and
$
 S_(j,a)=sum_(y in cal(R)) e(1/2 y^T A y+v^T y+c).
$
Reducing $M_(i j)$ *before* multiplying by two makes the displayed matrix convention valid also on the diagonal. No primeness or factorization condition on $T$ is involved.

Each coefficient takes a bounded number of integer evaluations of a known quadratic expression and modular reductions. The range lemma bounds the probes, and all bases, shifts and scalars use polynomially many bits. The number of variables, table entries and unit types is polynomial in $b$. A list of coefficients of an entire series is never needed. For $N_a$ use the geometric-sum inverse of @geo-access before taking the representative. The extra $15$ scalar ranks for inversion and three for evaluation at a label fit the scalar bound of @geo-price, since the unit inputs have level at most $154$ and $154 dot 50+15+3<7803$. The schedule #raw("TateLaurentAccess") uses a looser uniform rank $7800+15+3=7818$ for the negative representatives. Values of $P_a,N_a$ at a fixed point can thus be retained for that single point or recomputed.

#theorem[Reduction to sharp quadratic sums][
For the two readers of @grp-boxes it suffices to compute @laurent-accuracy for boxes of positive integral side lengths in dimension at most $13d$ with origins, lengths and rational table entries of bit size $O(w+log(b+1))$. Apart from these calls, the running time is $2^(O(w))$ and the space is polynomial in $b$. These resource bounds apply also when the point promises fail.
]

#proof[
The dimension and widths were proved above. The common denominator $T$, the number $R_*+1$ of labels and the generator search range are all bounded by a fixed polynomial in $H,ell,m+1$, hence by $2^(O(w))$. The same bound holds for the number of products and choices, the interpolations and the scans in @recover. The algorithms use fixed-depth nests of these scans and polynomial-length data, including the sign, product and choice indices. Neither a product of the box lengths nor a joint enumeration of all the unit exponents appears as a loop bound. When any scalar sample vanishes the stated rule is total, and when a point premise fails the numerical data still have exactly the same size bounds. Combining the histogram calculation with the positive shift, the two interpolations and the signed reconstruction proves the claimed reduction.
]

== Counting the calls explicitly <laurent-count>

One can check the absence of a hidden product of lengths by bounding the calls to @laurent-accuracy in one evaluation of a digit box. Put $overline(R)=(N-1)(1+2U)V$. A schedule which reevaluates each coefficient when needed uses at most
$
  4d dot 2^(m+6d) (J+1)(H+1)^2 N^4
  (overline(R)+1)(2 overline(R)+1)
$
such calls. To see this, take $J+1$ coefficient indices for the basis variable and at most $2N$ residue requests per index, including both passes of the signed reconstruction. Each residue uses fewer than $N$ values of $z$. For each value there are $H+1$ low coefficients of the signed expression, $2^m$ branches and fewer than $N$ nonzero evaluation labels. Evaluating the unscaled representative takes at most $H+1$ coefficient requests. Each request uses at most $2d dot 4^(3d)$ choices, with fewer than $N$ further labels per choice. Each such label uses at most $overline(R)+1$ possible values of the quadratic, with at most $2 overline(R)+1$ frequencies for each. These are the four separate factors of $N$.

For example, $J,D_1=O(H^2)$ by $rate(b,m)<= (b+1)rate(2,m)$, $b,d,l,m=O(H)$ and $A_0 dot 2^(20m+54)<= B_*$. It follows that $C=O(U H^12)$, $N=O(U^2 H^24)$ and $overline(R)=O(U^3 H^35)$. The count above is therefore $O(d dot 2^(m+6d) U^14 H^170)$. The large powers are absolute. This calculation describes one mathematical schedule. It omits the cost of arithmetic besides the numerical queries and does not give an instruction count for the compiled machine. The machine proof allows additional reevaluation and charges it within the common bound.

*Lean correspondence.* The expansions and exponent bounds are #raw("LaurentWord") through #raw("LaurentLimit"). #raw("ShiftedProduct"), #raw("SingleLabel"), #raw("LaurentPolynomial") and #raw("LaurentFrequency") give the ordinary polynomial and the label. #raw("Histogram"), #raw("Polar"), #raw("PolarWord"), #raw("PolarPhase") and #raw("FourierBox") supply the signed rounding and rational table. #raw("LaurentAssembly") includes all product choices. In the machine proof the numerical routine consumes exactly the materialized table computed from these probes.
