#import "common.typ": *
#let diag = math.op("diag")
#let adj = math.op("adj")
#let bits = math.op("bits")

= Reduction of rational Gaussian sums <lat-reduction>

Even in one dimension a Gaussian centered at zero with width $2^h$, $h in NN$, has $2^(h+1)+1$ integer samples of magnitude at least $exp(-pi)$. Its width takes just $h+1$ bits to specify. A direct truncation can therefore be too costly even before an oscillating quadratic phase enters the problem. Our objective is to make the transformed sum narrow in *every integer coordinate*, with an explicit bound independent of its center. In particular we must do this even if the quadratic phase is degenerate.

Throughout this chapter $r$ is the local number of variables. The symbols $P,Q,H,E$ have local meanings in this chapter. Put $e(t)=exp(2 pi i t)$. Let $S$ be diagonal with positive rational diagonal entries $s_j$, let $a,v in QQ^r$, $c in QQ$, and let $A$ be symmetric and rational with $abs(A_(j k)) <= 2$. Consider
$
  sum_(x in ZZ^r) exp(-pi norm(S^(-1)(x-a))^2)
     e(1/2 x^T A x + v^T x+c).
$ <lat-original>
The following form of a summand keeps track of translations and phases. Write
$
  H &= Y-i X, quad H^T=H, quad Y=Re H>0, \
  Theta(H,a,beta,gamma) &=
  sum_(x in ZZ^r) exp(-pi u^T H u) e(beta^T u + gamma), quad u=x-a.
$ <lat-packet>
We call the four parameters a packet. The input packet has
$
 Y=S^(-2), quad X=A, quad
 beta=v+A a, quad gamma=c+v^T a+1/2 a^T A a .
$
Expansion in $u$ gives the original sum. We assume real $a,beta,gamma$ and *positive definite* $Y$ throughout. Thus every packet converges absolutely. Indeed $u^T Y u >= delta norm(u)^2$ for some $delta>0$, and the resulting majorant separates as a product of convergent one-dimensional Gaussian series. The value of $delta$ may be exponentially small.

#theorem[Reduction to a Cartesian sum][
Let $L$ be $2+r$ plus the total binary length of the rational input written as reduced fractions. Put
$
  E=2(r+1)^2, quad tau=r(4+2r), quad R(t)=E(t+tau+1).
$
There is a deterministic computation using $(r+1)^(O(r)) L^(O(1))$ bit operations and $L^(O(1))$ working bits that produces a rational packet $(H_ast,a_ast,beta_ast,gamma_ast)$ and a list of Gaussian rationals $z_j$ with $Re z_j>0$. Here a rational packet has $H_ast in QQ(i)^(r times r)$ and all remaining data rational. With the principal square roots taken separately, its output satisfies
$
 Theta(H,a,beta,gamma) &= alpha Theta(H_ast,a_ast,beta_ast,gamma_ast), quad
 alpha=product_j sqrt(z_j), \
 y_j^2 &<= E y^T (Re H_ast) y quad (y in RR^r, 1<=j<=r).
$
If $D$ is a positive common denominator of the real and imaginary parts of the input $H$, then $abs(alpha)<=D^(r slash 2)$. For $t in NN$, restricting the transformed sum to
$
   floor(a_(ast,j)) - R(t) <= x_j <= floor(a_(ast,j)) + R(t)
   quad (1<=j<=r)
$ <lat-cube>
has absolute error at most $2^(-t)$ *before* multiplication by $alpha$. The cube contains exactly $(2R(t)+1)^r$ points.
]

The bit bound in this statement concerns construction of the parameters and the radical list. Evaluating the retained terms and controlling roundoff are separate steps. The proof below gives exact elementary transformations, a construction of a short integral frame, an algorithm converting the frame into those transformations, and uniform bit bounds. We give the required exact lattice reduction argument as part of the proof.

When $r=0$, the packet is $e(gamma)$, both lists of variables are empty and the radical product is one. The unique empty index is retained. We henceforth take $r>=1$. The bound $2$ on entries of $A$ is convenient for the explicit constants. For an unrestricted rational phase, replace each entry $z$ by $z-2 floor(z/2)$ before forming the packet. This preserves symmetry and changes $1/2 x^T A x$ by an integer at every integral $x$.

== Relation to earlier methods <lat-prior>

Symplectic transformations and characteristic corrections are classical in theta theory #prior("DLMF", loc: "§21.5"). Reduction to accelerate theta evaluation is studied by #prior("DHBHS"), #prior("FJK") and #prior("EK"). The latter give a uniform quasi-linear precision algorithm for modified theta functions at reduced points, with a factor $2^(O(r log^2 r))$ in Theorem 1.4. Their Algorithm 2.6 and Proposition 2.7 describe a stronger reduction objective and prove termination in exact arithmetic. Here the precision dependence may be larger. We need a bound starting with the original rational input and a smaller exponent in the dimension. Related uses of reduction include symplectic Lenstra–Lenstra–Lovász (LLL) reduction #prior("GHN") and estimates for incomplete quadratic sums #prior("MW").

The immediate algorithmic precedent is #prior("Zhang", loc: "§6 and Appendix A"). Zhang's bilinear phase permits Fourier transformation of one group of variables to obtain a real Gaussian on a shifted lattice with a linear character. A primal and dual split then controls enumeration. A general symmetric phase can retain a complex quadratic term at every stage. We construct an isotropic half-rank frame for a doubled metric and straighten it by scalar Fourier steps and integral shears. We give the corresponding denominator and multiplier estimates explicitly. The underlying recursive reduction and much of its Lean specification are due to Zhang #prior("ZhangLean"). The proof makes no claim of priority for the elementary theta transformations, the use of short vectors, or the recursive shortest-vector algorithm.

== Two exact transformations <lat-transforms>

For real column vectors $p,q$ set
$
 cal(G)_H (p,q)=(p-X q)^T Y^(-1)(p-X q)+q^T Y q .
$ <lat-metric>
For $z in CC^r$ put $p=-Im(H z)$, $q=Re z$. These data determine $z$ uniquely, since $Im z=-Y^(-1)(p-X q)$. The real part of the Hermitian product is
$
    Re(z^* H z)=cal(G)_H (p,q).
$
Indeed the real symmetric matrices $X,Y$ are Hermitian, so only $Y$ contributes. The use of conjugation here is essential. The exponent in the packet uses the bilinear square.

#lemma[Integral shear][
For a symmetric integer matrix $K$ write $lambda_j=K_(j j)/2$. The replacements
$
 H' &= H+i K, quad a'=a, \
 beta' &= beta-K a+lambda, quad
 gamma'=gamma+lambda^T a-1/2 a^T K a
$
preserve the summand at every lattice point. Simultaneously replacing $(p,q)$ by $(p-K q,q)$ preserves the value of the doubled metric.
]
#proof[
The difference in turns is
$
   -1/2 u^T K u+(lambda-K a)^T u+lambda^T a-1/2 a^T K a
       =(sum_j K_(j j)x_j-x^T K x)/2 .
$
Off-diagonal terms occur twice, and $x_j-x_j^2$ is even. The difference is integral, including for odd diagonal entries. The new $X$ is $X-K$, so the two real terms in the metric are unchanged.
]

#lemma[One Fourier coordinate][
Permute the notation so the chosen coordinate is first. Write
$
 H=mat(h, f^T; f, B), quad
 H'=mat(h^(-1), -i h^(-1) f^T; -i h^(-1) f, B-h^(-1) f f^T).
$
Change $(a_1,beta_1)$ to $(beta_1,-a_1)$, keep the remaining coordinates of both vectors and put $gamma'=gamma-a_1 beta_1$. Then $H'$ is symmetric with positive definite real part and
$
 Theta(H,a,beta,gamma)=1/sqrt(h) Theta(H',a',beta',gamma').
$
The simultaneous rotation $(p_1,q_1) mapsto (-q_1,p_1)$, fixing the other coordinates, preserves the doubled metric.
]
#proof[
Since $Re h>0$, the following change of variables on the complex graph is invertible. Keep all but the first coordinate of $z$ and set $z'_1=i (H z)_1$. Multiplication gives
$
   (H' z')_1=i z_1, quad (H'z')_j=(H z)_j quad (j>1).
$
The real part of $overline(z'_1)(H'z')_1$ equals that of $overline(z_1)(H z)_1$. Thus the Hermitian energies agree, proving positivity by invertibility. The real $p,q$ coordinates transform as claimed. Symmetry of $H'$ follows from the displayed formula.

Fix the other summation variables and denote their displacements by $y$. With the Fourier convention $e(-k x)$, the transform at integer $k$ of the first-coordinate factor is
$
  e(-k a_1) integral_RR exp(-pi h t^2 - 2 pi f^T y t) e((beta_1-k)t) dif t \
  = frac(e(-k a_1),sqrt(h)) exp(pi frac((f^T y + i (k-beta_1))^2,h)).
$
To justify the integral for complex coefficients, use the real Gaussian integral with a real linear term and positive real $h$. Continue first the linear coefficient to the entire plane and then $h$ to the right half-plane. On compact subsets the integrands and their derivatives are dominated by a polynomial times $exp(-c_1 t^2+c_2 abs(t))$ with $c_1>0$. This selects the analytic square root positive on the real axis. Poisson summation applies to this Schwartz function #prior("DLMF", loc: "1.8.14"). Expanding the square gives the three blocks of $H'$ and
$-k a_1=-a_1(k-beta_1)-a_1 beta_1$ gives the new phase. Both full lattice series converge absolutely by the positivity already proved, justifying the summation over $y$.
]

The arguments of the individual pivots matter. Four diagonal pivots $h=1+2i$ give the product $h^(-2)$. Taking the reciprocal of the principal square root of $h^4$ instead would reverse the sign. We retain $z_j=1/h_j$ for each pivot in its order of occurrence. These lie in the open right half-plane, where $sqrt(1/h_j)=1/sqrt(h_j)$.


== Constructing a short isotropic frame <lat-frame>

An integral frame is a pair of $r times r$ integer matrices $(P,Q)$, viewed as the columns of $mat(P; Q)$. It is *primitive* if there are integer matrices $U,V$ with $U P+V Q=I$. Thus its columns split off as a direct summand. It is *isotropic* if $P^T Q=Q^T P$. The Gram matrix of its columns for the doubled metric is
$
 G=(P-X Q)^T Y^(-1)(P-X Q)+Q^T Y Q.
$ <lat-frame-gram>
It is positive definite for a primitive frame. Each elementary transformation preserves primitivity and isotropy. In fact the integer operations are invertible and preserve the alternating form $p^T q'-q^T p'$, by symmetry of the shear matrix and by the determinant-one coordinate rotation. When we apply the same operations to the frame and the packet, the two lemmas above show that $G$ itself stays fixed.

The construction uses Hermite–Korkine–Zolotarev reduction, abbreviated HKZ. For a Euclidean basis this means that its Gram–Schmidt coefficients off the diagonal have absolute value at most $1/2$, and that at every index the projected column is a shortest nonzero vector in the projected lattice obtained by removing the preceding columns. The shortest-vector requirement includes the first index. We work with rational Gram matrices and integral changes of basis. The exact algorithm and its resource analysis are given below.

#lemma[Cube bound][
A Euclidean lattice of positive rank $m$ and covolume $V$ in its span has a nonzero vector of length at most $sqrt(m) V^(1 slash m)$.
]
#proof[
A cube in the span of side $l>V^(1 slash m)$ has volume greater than a fundamental parallelepiped. Translating the pieces of the cube in different cells to one cell gives an overlap of positive volume. Two points of the cube therefore differ by a nonzero lattice vector, of length at most $sqrt(m) l$. Discreteness in a bounded ball permits passage to the limit.
]

A state of even rank $m$ consists of a rational positive definite symmetric matrix $M$ and an integral skew-symmetric unimodular matrix $J$ of that size, satisfying
$
  det M <= 1, quad
  (x^T J y)^2 <= (x^T M x)(y^T M y) quad (x,y in RR^m).
$ <lat-state>
An integral unimodular congruence on both matrices preserves these properties. For rank $2r$ at the input take
$
   F=mat(S,-S A; 0,S^(-1)), quad M=F^T F, quad
   J=mat(0,I; -I,0).
$
Here $det F=1$, $F^T J F=J$ by symmetry of $A$, and $J$ is orthogonal. Cauchy–Schwarz on $F x$ and $J F y$ gives the inequality. The Gram form of $M$ is exactly the doubled metric of the input.

#prop[Primitive columns of bounded norm][
Starting from a state of rank $2r$, one can produce $r$ integral columns which have an integral left inverse, have zero pairings with one another for $J$, and have squared lengths at most $E$ for $M$. The algorithm uses one HKZ reduction at each positive even rank $2r,2r-2,...,2$.
]
#proof[
We describe the rank-$m$ step for positive even $m$. Work in the coordinates of the HKZ basis, transforming both matrices by congruence. The first vector is now $e_1$ with squared length $a_0=M_(1 1)<=m$, by the cube bound with $V=sqrt(det M)<=1$. Write the first row of $J$ as $(0,t^T)$. The vector $t$ is primitive since a common factor divides $det J$. Complete it to the first column of an integral unimodular matrix $T$. The elementary Bézout construction, including bounds, is given below. Apply a second congruence by $diag(1,T^(-T))$ to both matrices. This fixes $e_1$ and its length and makes the first row of $J$ equal to $(0,1,0,...,0)$.

With the matrices now in these coordinates, write
$
   M=mat(a_0,u^T; u,B), quad V=B-a_0^(-1) u u^T.
$
For any tail vector $y$, the lift $(-a_0^(-1) u^T y,y)$ minimizes the squared length among its lifts, attaining $y^T V y$. In particular $V$ is positive definite. Form $M'$ by deleting the first row and column of $V$, and $J'$ by deleting the first two rows and columns of $J$. Expansion along row one and then the matching column gives $det J'=det J$. A remaining vector lifts to a tail vector with first entry zero and then to its minimizing real lift. Pairings between such lifts equal the pairings for $J'$, because the removed first axis pairs only with the second. Hence the state inequality descends.

The determinant bound needs more care. Take $y=V^(-1)e_1$ in the tail space and use its minimizing lift $tilde(y)$. Its squared length is $y_1>0$, and $e_1^T J tilde(y)=y_1$. The state inequality gives $y_1^2<=a_0 y_1$. Consequently
$
 det M'=det(V) (V^(-1))_(1 1) <= a_0 det(V)=det M.
$
This covers $m=2$ with the empty determinant equal to one. Thus the child is again a state and has rank $m-2$.

Recursively construct the child columns, returning no columns at rank zero. For a child column $z$, set $y=(0,z)$ and return the integral lift
$
   (floor(-(u^T y)/a_0),y).
$
This changes the minimizing coordinate by some $delta$ with $abs(delta)<1$, increasing the squared length by $a_0 delta^2<a_0$. Prepend $e_1$. Pairings are still zero. For primitivity, extend the integral left inverse of the child columns by zeros on the two deleted coordinates. The resulting functionals read all the child coefficients and kill $e_1$. Subtract their integer combinations from the first-coordinate functional to cancel the first entries of the lifts. This reads the coefficient of $e_1$ and constructs an integral left inverse. Undo both changes of coordinates on the returned vectors. At each rank $m$ a new column costs at most $m$ in squared length and every older one gains less than $m$. The total per column is at most $2+4+...+2r=r(r+1)<=E$.
]

Applied to $F^T F,J$ this gives a primitive isotropic frame with $G_(j j)<=E$ for all $j$. There is a computable bound on its integer entries depending only on the widths and the phase bound. Define
$
 C=2+sum_j (ceil(s_j^2)+ceil(s_j^(-2))), quad B_0=(1+r C)(C E+1).
$ <lat-frame-cap>
For a column $(p,q)$ the two nonnegative terms in its squared length separately satisfy
$
  (p-A q)^T S^2(p-A q)<=E, quad q^T S^(-2) q<=E .
$
The diagonal form gives $abs((p-A q)_j)^2<=C E$ and $abs(q_j)^2<=C E$. Use $sqrt(C E)<=C E+1$ and $abs(A_(j k))<=2<=C$ to obtain the bound $B_0$ on both blocks. We emphasize that this bound is used for the clock and size estimates. A search over frames in this range could cost exponentially more than the stated time.


== Straightening the frame by scalar moves <lat-word>

We now construct an ordered list of the two transformations that sends $(P,Q)$ to $(P_f,0)$. It may pass through singular lower blocks. No Fourier pivot depends on the invertibility of that block.

#lemma[An invertible lower block][
For a primitive isotropic frame, some sequence of at most $r$ coordinate rotations makes $Q$ nonsingular. Rotations preserve the maximum absolute entry.
]
#proof[
If $Q$ is singular, take a nonzero rational $x$ with $Q x=0$ and let $y=P x$. Primitivity gives $y!=0$, and isotropy gives $y^T Q=0$. Choose $j$ with $y_j!=0$. Rotation replaces row $j$ of $Q$ by row $j$ of $P$. For any $z$ in the new kernel, $Q z$ is supported on $j$, so $y^T Q z=0$ forces $Q z=0$. The old vector $x$ is absent from the new kernel. Thus the kernel dimension strictly decreases. Each step permutes and changes signs of entries in the combined frame.
]

The implementation searches all rotation words of length at most $r$ in depth-first order, testing the current word before trying its children in increasing coordinate order. It stops at the first nonsingular lower block. The lemma proves success. The kernel argument also yields a polynomial-time choice of rotations by exact elimination. The stated search tests at most
$1+r+...+r^r<=(r+1)^r$ words, by the binomial expansion, and can retain only the current path.

When $Q$ is nonsingular, put $n=det Q$ and $T=P Q^(-1)$. Isotropy implies $T^T=T$. Center each entry of $T$ by subtracting a nearest integer, using the following deterministic convention on a fraction $u/n$ with signed integral $n!=0$. Choose $k_0$ by Euclidean division
$
   2u+abs(n)=2n k_0+v_0, quad 0<=v_0<2 abs(n).
$
Thus $abs(u/n-k_0)<=1/2$, including at ties for either sign of $n$. In the algorithm $u=(P adj(Q))_(j k)$ for the corresponding entry. The common signed denominator ensures that the rounding matrix $K$ is symmetric. The shear $P mapsto P-K Q$ centers $T$ and leaves $Q$ fixed. For the next lemma use $P,T$ for their centered values.

#lemma[One or two rotations][
If $P!=0$, a word of length at most two in the rotations gives a lower block $Q'$ satisfying
$
   0 < abs(det Q') <= 1/2 abs(det Q).
$
If no such word exists, rotating each coordinate once finishes with lower block zero and upper block unimodular.
]
#proof[
Rotating the distinct coordinates of a subset $I$ once each replaces those rows of $Q$ by the corresponding rows of $T Q$. Factoring out $Q$ and expanding along the remaining identity rows gives
$
     det Q'=det(T_(I,I)) det Q.
$
For $I={j}$ a nonzero $T_(j j)$ suffices, because its absolute value is at most $1/2$. If all diagonal entries vanish and $P!=0$, some $T_(j k)!=0$ for $j!=k$. For $I={j,k}$ the principal minor is $-T_(j k)^2$, with magnitude in $(0,1/4]$. In this case the intermediate lower block is singular. The proof requires only the final two-row identity. If there is no successful word, then $T=0$ and $P=0$. Rotating all coordinates gives $(-Q,0)$. Primitivity supplies an integral left inverse of the resulting upper block, so its determinant is a unit.
]

For example, put $J_2=mat(0,1;1,0)$, $P=J_2$, $Q=2I_2$, $X=J_2/2$ and $Y=I_2/4$. The stacked columns are primitive since $P$ is unimodular, are isotropic and have Gram matrix $I_2$. Centering gives $P=-J_2$ because the positive half-integer ties round up with this denominator. Either single rotation gives singular $Q$. Rotating both gives $Q'=-J_2$, of determinant $-1$. Thus the two-step probe genuinely needs to admit a singular intermediate block.

At each round, center, then use the same depth-first probe with depth two and the displayed determinant test. If it succeeds, apply the winning rotations and repeat. At a miss, use the final sequence of $r$ rotations and stop. Define
$
     D_0=r! B_0^r, quad S_0=r! D_0, quad
     m_0=floor(log_2 D_0)+1 .
$
After the initial probe, $1<=abs(det Q)<=D_0$ by the determinant expansion. Each successful round at least halves this positive integer, so the final miss occurs within $m_0$ rounds. The number of elementary moves including shears is at most
$
     N_0=2r+3m_0.
$ <lat-length>

#lemma[Size of the shears][
Throughout this procedure every shear entry has magnitude at most $S_0$. After any prefix of $k$ moves the frame entries have magnitudes at most $B_0(1+r S_0)^k$.
]
#proof[
Each numerator $(P adj(Q))_(j k)$ is the determinant of $Q$ with row $k$ replaced by row $j$ of $P$. Initially every such minor has magnitude at most $D_0$. Immediately after centering, every row in the combined frame is a linear combination of rows of the current $Q$ with coefficients of magnitude at most one. This holds also after any sequence of rotations, with respect to that same $Q$. Consequently every determinant of $r$ of those rows has magnitude at most $r! abs(det Q)<=S_0$. This estimate restarts after each centering and controls all numerators at the next one. Any nearest integer to $u/n$ has absolute value at most $abs(u)$ when $u,n$ are integers and $n!=0$. Thus $K$ has the stated bound. A shear increases the maximum absolute entry by at most the factor $1+r S_0$, giving the second assertion.
]

All bounds in this construction have polynomial bit length in $L$, and $N_0$ itself is polynomial in $L$. The determinant tests and adjugates can be computed by exact polynomial-time elimination as justified below. The first probe dominates the number of determinant tests, up to a polynomial factor. In particular only the integer frame has to be updated during the probes. Once a word is selected, it is applied to the original packet in its indicated order.

== Final basis change and amplification <lat-gain>

Write $H_f=Y_f-i X_f$ for the last matrix before reindexing, and similarly for the two shifts and constant. The calculation preserved $G$ and the final frame has the form $(P_f,0)$. Hence
$
 G=P_f^T Y_f^(-1) P_f, quad U=P_f^T, quad abs(det U)=1.
$
The substitution $x' = U x$ is a bijection of $ZZ^r$. It gives the new packet
$
 H_ast=U^(-T) H_f U^(-1), quad a_ast=U a_f, quad
 beta_ast=U^(-T) beta_f, quad gamma_ast=gamma_f.
$
Thus $Re H_ast=G^(-1)$. For any $y in RR^r$, use Cauchy–Schwarz in the $G$-inner product on $e_j$ and $G^(-1)y$ to get
$
    y_j^2 <= G_(j j) y^T G^(-1) y <= E y^T (Re H_ast) y.
$ <lat-axis>
Only a bound on the diagonal of the primal Gram matrix was needed.

#lemma[Exact gain][
Let $alpha$ be the product of the scalar inverse roots, and use $H,P,Q$ for the initial data. Then
$
      abs(alpha)^2 abs(det(P-i H Q))=1 .
$ <lat-balance>
]
#proof[
Track the matrix $P-i H Q$ through the same transformations. A shear leaves it unchanged. At the first-coordinate Fourier step use the notation $h,f,B$ of the scalar formula. If $R_1$ is its old first row and $R_2$ the matrix of remaining rows, direct substitution gives the new rows
$
      -i h^(-1) R_1, quad R_2-h^(-1) f R_1 .
$
The first row is scaled by $-i/h$, and the remaining rows differ from their predecessors by multiples of the old first row. The determinant magnitude therefore acquires a factor $1/abs(h)$, exactly the square of the magnitude of the new scalar multiplier. The final determinant is $det P_f=plus.minus 1$, giving the claimed identity after multiplication over the word.
]
In particular $det(P-i H Q)!=0$. Multiplying its matrix by a common denominator $D$ of $H$ produces a Gaussian integer matrix. A nonzero Gaussian integer has modulus at least one, so $abs(alpha)^2<=D^r$. For later use, a valid $D$ is the product of all positive denominators in the input packet, including both components of every complex entry, the shifts and the constant. Defining $bits(D)=floor(log_2 D)+1$ we obtain the simple bound
$
      abs(alpha)<=2^(r bits(D)).
$


== The truncation estimate <lat-tail>

#lemma[Shifted one-dimensional mass][
For any $u in RR$ and $w>0$,
$
   sum_(j in ZZ) exp(-pi ((j-u)/w)^2) <= 1+w .
$
]
#proof[
For each height $0<h<1$, the real points where this Gaussian exceeds $h$ form a bounded interval containing at most its length plus one integers. Integrating the count in $h$ gives the series by nonnegative summation. The integral of the length is the real Gaussian integral, equal to $w$.
]

Take a point $x$ outside the cube in the theorem and let $y=x-a_ast$, $q_0=y^T (Re H_ast)y$, $k=t+tau+1$. Some $abs(y_j)>=k E$ by the two inequalities defining the integer floor. The axis estimate gives $q_0>=k^2 E>=k$. Summation of the same estimate over all axes gives
$
  sum_j (y_j/(2E))^2 <= (r E q_0)/(4 E^2) <= q_0/4.
$
Since $pi>=2$, this leaves
$
    pi q_0 >= k + pi sum_j (y_j/(2E))^2.
$
The total omitted absolute mass is at most
$
   exp(-k)(1+2 E)^r <= exp(-k) 2^tau <= 2^(-t),
$
because $r+1<=2^r$ implies $1+2 E<=2^(4+2r)$. The estimate holds for arbitrary real centers. The use of the floor makes the cube exactly a product of integer intervals of the specified cardinalities. There is no numerical test against a nearly integral ellipsoid boundary. To budget an error $2^(-u)$ for the omitted part after multiplication it suffices to take $t=u+r bits(D)$.

== Heights of the exact packet data <lat-heights>

We next justify the cost of computing the packet after the frame has been constructed. We use reduced integer fractions and represent Gaussian rationals by pairs of such fractions. All bit lengths in the following arguments are binary. An elementary arithmetic operation, comparison, Euclidean division, gcd or integer square root costs polynomial time and space at the indicated lengths, by ordinary integer arithmetic. For example, long division permits a gcd computation in polynomial time since the nonnegative remainder halves in at most two steps. Binary search for an integer square root takes linearly many comparisons in the bit length.

=== Elimination with arbitrary pivots

Let $M$ be a square rational matrix of size at most $s$. Take $D$ to be the product of its positive denominators and $A_0>=1$ to be the ceiling of the maximum of one and its entry magnitudes. Both have polynomial bit length. Use row pivoting in the first column and recurse on the Schur complement. A zero first column gives determinant zero and the empty determinant is one. This algorithm handles the possibly singular matrices encountered by the probes and the nonsymmetric minors needed for adjugates.

To see the bit bound, let $U_0=s!(D A_0+1)^s$. At an active matrix $M'$ keep a positive integer $l<=U_0$ for which every square $j$-row submatrix $B$ satisfies
$
    l D^j det B in ZZ, quad abs(l D^j det B)<=U_0 .
$
Initially $l=1$ works by the determinant expansion. Row permutations preserve both assertions. With nonzero pivot $a_0$, any submatrix of the Schur complement can be bordered with the pivot row and column in $M'$. The bordered determinant equals $a_0$ times the determinant in question, by subtracting multiples of the first row. Thus $l'=abs(l D a_0)$ is a positive integer at most $U_0$ and works for the next matrix. The identity includes singular bordered minors. At every stage the case $j=1$ bounds the reduced entry numerators and denominators. The returned determinant is zero or a signed product of at most $s$ nonzero pivots. This proves polynomial bit complexity for determinants, adjugates, and inverses with nonzero determinant. For repeated projections we will also use a version of this argument with arbitrary integral changes of basis.

=== A single denominator for each prefix

A direct formula for every prefix avoids compounding height estimates through $N_0$ rational matrix updates. Write $Z=i H=X+i Y$ for the *initial* period matrix. Let the integer matrix acting on $(p,q)$ after a prefix of the selected word be
$
 M=mat(A_1,B_1; C_1,D_1), quad
 W=(1+r S_0)^(N_0).
$
Every entry has magnitude at most $W$, by applying the shear growth estimate to each column of the identity. The graph calculation used above applies to the complex pair $(Z z,z)$. For a shear the new pair is $((Z-K) z,z)$. For a rotation the new first coordinate of the lower component is $(Z z)_1$ and that of the upper component is $-z_1$, with the same notation at the current step. The map from old to new lower coordinates is invertible at every step because $i h!=0$. Consequently
$
    R=C_1 Z+D_1 quad "is invertible", quad Z' R=A_1 Z+B_1 ,
$
where $Z'$ is the period matrix after the prefix.

For a common denominator $D$ of the input packet and $A_0>=1$ bounding the moduli of the original entries of $Z$, put
$
      T=D W(r A_0+1), quad U_0=r! T^r.
$
Both $D R$ and $D(A_1 Z+B_1)$ have Gaussian integer entries of modulus at most $T$. Solving row by row, every entry of $Z'$ is a ratio of two Gaussian integers of modulus at most $U_0$. The common denominator is $det(D R)$ and the numerators are determinants with one row replaced. Conjugating the denominator gives a positive integer denominator of size at most $U_0^2$, and both real numerators have magnitude at most $U_0^2$. The same estimate by reversing a nonzero ratio applies to each reciprocal pivot $1/h=i/Z'_(j j)$. The bound is uniform over *all* prefixes. Choosing $A_0$ from the input and $D$ as the original denominator product gives polynomial bit length.

The two shifts keep denominators dividing $2D$ since only integral linear maps and half-integers occur. The phase constant keeps denominator dividing $8D^2$, by its two update formulas. Suppose the shift entries are bounded in absolute value by $V>=1$ and the constant by $V^2$. The formulas allow the replacement
$
       V mapsto (2+(r+1)^2 S_0)V
$
for one move. Indeed a shear adds at most $r S_0 V+S_0/2$ to a frequency and at most $(r S_0 V+r^2 S_0 V^2)/2$ to the absolute constant. A rotation permutes shifts up to signs and adds at most $V^2$ to the absolute constant. The logarithm of $V$ therefore increases by only a polynomial amount in the whole word.

Finally the matrix $U$ of the final basis change has entries bounded by $B_0 W$. Its inverse is $det(U) adj(U)$ by unimodularity. The cofactor estimate bounds its bit length, and the last congruence and shift updates are ordinary matrix products. All intermediate scalar operations in each update have polynomial length, since they use a fixed number of matrix products, scalar divisions and sums over polynomially many entries of the bounded data. Storing the current matrices explicitly avoids repeated evaluation of earlier matrix expressions. This proves the asserted polynomial cost after selection, and bounds the size of every scalar root argument without approximating it.


== Rational reduction in polynomial space <lat-hkz>

We supply the computational result used in the frame construction. The exponent in the rank may be much less favorable than in the best analyses of shortest-vector enumeration. The essential points here are the order $m^(O(m))$, polynomial space, and uniform control of rational sizes for the specific recursion.

#prop[Exact HKZ subroutine][
Given a positive definite rational symmetric Gram matrix of rank $m$ and binary input length $l$, a unimodular integer matrix effecting HKZ reduction and the corresponding reduced Gram matrix can be computed deterministically in
$
   (m+1)^(O(m)) (l+2)^(O(1))
$
bit operations with $(l+2)^(O(1))$ working bits. The polynomials are independent of $m$.
]

We use the LLL method #prior("LLL") and Kannan's recursive search #prior("Kannan"). See #prior("HS") for sharper enumeration estimates. The algorithm, including the bounded improvement loop, follows #prior("Zhang", loc: "Appendix A") and #prior("ZhangLean"). We give a proof with looser clocks and with a mixed-minor denominator invariant for the rational implementation. In particular, we charge each visit and each local computation separately. The following subsections prove the proposition.

=== Size reduction and swaps

Use any real realization of the basis $b_1,...,b_m$ with the given Gram matrix. Write $b_j^*$ for its orthogonalized columns and $h_j=norm(b_j^*)$. Define the coefficients by
$
   b_j=b_j^* + sum_(i<j) mu_(j i) b_i^* .
$
Only $h_i^2$ and the $mu_(j i)$ are needed. These are rational. Eliminating a first column uses the positive pivot $a_0=M_(1 1)$ and the Schur complement of that pivot. In particular $h_j^2$ is the ratio of consecutive leading Gram determinants. We always project away the span of a prefix of a basis. The projections of the remaining columns form a basis of the projected lattice, since they are independent and generate it.

A size-reduction pass makes all $abs(mu_(j i))<=1/2$. For clarity, the actual pass can be computed recursively. Write the leading row of $M$ as $(a_0,a_0 u^T)$. If the projected suffix has been size-reduced by an upper unitriangular matrix $V$, the change of basis
$
  mat(1,-floor(u^T V+1/2); 0,V)
$
finishes the pass, with rounding entrywise. The lower-right block performs the prescribed suffix change. The correction reduces exactly the remaining coefficients on the first column. This proves the assertion by induction and shows that each projected length and each prefix lattice is unchanged. Ties are rounded using $floor(x+1/2)$.

After a pass exchange the first adjacent pair failing
$
    h_(j+1)^2 + mu_(j+1,j)^2 h_j^2 >= delta h_j^2 ,
$ <lat-lovasz>
then repeat the pass. For LLL take $delta=3/4$. To see termination, let $D$ be the least common multiple of the denominators of the initial Gram matrix. This also clears the entries after any integral congruence. Write $M_j$ for the leading $j$-row principal block of the current Gram matrix. The potential
$
    Pi=product_(j=1)^m det(D M_j)
$
is a positive integer. It is unchanged by size reduction. At an exchange of positions $j,j+1$ only factor $j$ changes, by the ratio of the left side of the test to $h_j^2$. Thus each exchange multiplies the potential by less than $3/4$. Three exchanges more than halve it. The initial value $Pi_0$ has polynomial bit length by the determinant bound. For example, if entries of the initial Gram have magnitudes at most $A>=1$, then Hadamard's inequality gives $Pi_0<=(D A)^(m(m+1) slash 2)$. It follows that
$
     3 bits(Pi_0)+3
$
passes suffice. The least common multiple, potential and this bound can themselves be calculated by exact polynomial-time arithmetic. In a recursive calculation of the potential, eliminating a first pivot in rank $j$ contributes its $j$th power, since that pivot occurs in all $j$ leading determinants. The bordered-minor estimate controls the intermediate pivots. At termination $h_(j+1)^2>=h_j^2/2$. If $j$ is the largest index with nonzero integer coefficient, the component along $b_j^*$ is a nonzero integral multiple of $b_j^*$. The length is therefore at least $h_j$. Thus
$
   h_1<=2^((m-1) slash 2) lambda_1,
$
where $lambda_1$ is the shortest nonzero length. The same assertion holds on every projected suffix.

In rank two use $delta=1$. At termination $h_2^2>=(1-mu_(2 1)^2)h_1^2>=(3/4)h_1^2$, and the first column is shortest. For coefficient $plus.minus 1$ on the second vector, size reduction has minimized the attainable norm, and for a coefficient of absolute value at least two the perpendicular component has length at least $sqrt(3) h_1$. To check the clock, suppose a size-reduced pair $b_1,b_2$ is exchanged with
$
       3/4 norm(b_1)^2 <= norm(b_2)^2 < norm(b_1)^2 .
$
The next nearest multiplier has absolute value at most one because $2 abs(b_1^T b_2)<=norm(b_1)^2$. The candidates $b_1,b_1+b_2,b_1-b_2$ all have norm at least $norm(b_2)$ by the same inequality. Hence this can only be the last exchange. All others reduce the potential by the previous factor, so the same clock suffices.

=== Sizes within a pass

We give details since a cost bound on successful reduction calls alone would leave the sizes of their internal registers unspecified. Before and after every exchange, each individual positive integral factor of $Pi$ is at most $Pi_0$. Include the empty determinant one. Hence
$
     1/(D Pi_0) <= h_j^2 <= Pi_0/D.
$
Immediately after a size reduction each squared column length is at most $m Pi_0/D$ by its orthogonal expansion. An exchange permutes the columns, so the same bound covers entries going into the next pass, by Cauchy–Schwarz. The first pass starts with the input bound.

For a positive definite Gram matrix $M$ and a column $z$ we have
$
     abs(z_i)^2 <= (M^(-1))_(i i) z^T M z
$ <lat-coordinates>
by the same inner product argument used for the transformed sum. All entries of the inverse of the original Gram matrix have polynomial bit length by elimination. Taking $z$ to be each column of the accumulated basis change bounds that integral matrix at every pass boundary in the original coordinates. For a projected suffix inside a pass, use its own input Gram matrix in this inequality. Each such matrix is obtained by eliminating a prefix of the current Gram matrix, so one application of the bordered-minor bound covers all these matrices and their inverses. The projected orthogonal lengths are just a suffix of the same $h_i$. The size-reduced output in that suffix therefore has polynomial-bit integral coordinates. This bounds every returned $V$ in the recursive implementation of a pass. Forming the coefficient row $u^T V$, including all partial sums, costs polynomial time and space because $u$ is obtained by division by one bounded rational pivot. The number of active suffixes is at most $m$. Thus the entire pass and the whole LLL or planar reduction have polynomial bit cost, including intermediate basis updates.

=== Completion of a primitive vector

Let $z$ be a primitive integral vector of length $m>=1$ with entries bounded by $B>=1$ in magnitude. Start with the identity and a distinguished column $c_1=e_1$, keeping an integer $a=z_1$. After processing a prefix, $a c_1$ equals the part of $z$ in that prefix. For a new nonzero entry $b=z_j$, use $g=gcd(a,b)>0$ and Bézout coefficients $u,v$ satisfying $a u+b v=g$. Replace the pair of columns by
$
     (c_1,c_j) mat(a/g,-v; b/g,u)
$
and put $a=g$. The determinant is one. The new distinguished column times $g$ is the previous partial vector plus $b e_j$, since column $j$ was unused. Zero entries require no update. Correct a negative sign at the end when necessary. The final content is one by primitivity and the distinguished column is $z$.

For the coefficient bound, run the extended Euclidean algorithm on absolute values and restore signs. If a remainder starts at zero, one can use a signed unit coefficient on the other input. For positive remainders $x,y$ and one of the two corresponding pairs of coefficients $s,t$, set $q=floor(y/x)$. The update
$
  (x,y) mapsto (y-q x,x), quad (s,t) mapsto (t-q s,s)
$
does not increase $y abs(s)+x abs(t)$, by the triangle inequality. This quantity starts at most $B$. The last nonzero remainder and its coefficient were already present in the preceding pair. Thus each coefficient is bounded by $B$, and the intermediate products require only $O(log(2B))$ bits. Each column update increases the maximum magnitude by at most a factor $2B$. The final matrix and every partial product have entries at most $(2B)^m$ in magnitude, and the inverse has entries at most $m!((2B)^m+1)^m$ by cofactors.

=== Recursive reduction and the improvement test

Ranks zero and one need no change. Rank two uses planar reduction. In rank $m>=3$ first perform LLL. Next repeat the following operation. Project away the first column, recursively HKZ-reduce the suffix, lift its integral change by adjoining a first identity block, and size-reduce the resulting full basis. This preserves $b_1$ and leaves the projected suffix HKZ. Indeed adding earlier integral columns preserves each projected lattice and its leading projected vector. Test
$
    4 norm(b_2)^2 >= 3 norm(b_1)^2 .
$
On failure apply planar reduction to the first pair and repeat. On success exit the loop. Every failure cuts the first squared length by a factor strictly less than $3/4$, since the new first vector is shortest in the plane. Its squared length after initial LLL was at most $2^(m-1) lambda_1^2$ and can never fall below $lambda_1^2$. Therefore $4m+4$ tests more than suffice, including the final success.

On success $h_2^2>=h_1^2/2$ by size reduction. Enumerate all vectors of length at most $h_1$ as described next. Retain a single best nonzero vector, starting with $b_1$ and updating only on strict improvement. If the winner is $b_1$, the whole basis is HKZ. Otherwise its coefficient vector is primitive since dividing a nontrivial content would give a shorter vector. Use the preceding completion procedure to put the winner first. Perform LLL again. The shortest first column cannot be exchanged away, since the first adjacent test compares the actual second length with a strictly smaller threshold. Recursively reduce the projected suffix once more, lift and size-reduce as above. This proves HKZ correctness by induction, conditional only on the exact ball search.


=== Exact ball search and its size

Enumerate coefficients $z_m,...,z_1$ in that order. The squared length is
$
   sum_(j=1)^m h_j^2 (z_j-c_j)^2, quad
   c_j=-sum_(k>j) mu_(k j) z_k .
$
Equivalently, if the $j$-row leading block is $B$ and its cross block with the fixed suffix is $C$, then $c_j$ is the last coordinate of $-B^(-1) C z_(>j)$. Indeed this vector of free real coefficients minimizes the squared length for the given suffix by the normal equations. In the orthogonal expansion the first $j$ squared terms vanish at that minimizer, with the $j$th one fixing exactly the stated coordinate. Also $h_j^2=1/(B^(-1))_(j j)$ by the determinant ratio. These formulas permit recomputation from the original local Gram matrix at each node.

The remaining energy $E_0$ starts at $h_1^2$. At a step write the center as $a/d$ in lowest terms with $d>0$. For $E_0>=0$ the admissible integers are exactly
$
   ceil((a-M_0)/d) <= z_j <= floor((a+M_0)/d), quad
   M_0=floor(sqrt(floor((E_0 d^2)/h_j^2))).
$
This follows by multiplying the energy inequality by $d^2$ and using that $abs(d z_j-a)$ is integral. A negative budget or reversed endpoints give an empty interval. Scan from the upper end down, replacing $E_0$ by $E_0-h_j^2(z_j-c_j)^2$ on the child. Every complete vector in the closed ball and only such vectors are visited. Reject zero at a leaf. In particular the boundary vector $b_1$ belongs to the ball.

We bound all partial visits. Each index has at most $1+2h_1/h_j$ choices. Put $w_j=sqrt(2) h_j/h_1$ for $j>=2$. We have $w_2>=1$. Start a block at each $w_j>=1$ and extend it up to, but excluding, the next such index. In a block of length $k$, write $w$ for its first entry. In the lattice projected away from earlier columns, the first column is shortest even in the sublattice generated by the block, since the suffix is HKZ. Rescale lengths by $sqrt(2)/h_1$. The covolume of this sublattice in its span is the product of its scaled orthogonal lengths. The cube bound gives
$
  w^k <= k^(k slash 2) product_"block" w_j, quad
  product_"block" max(1,1/w_j) = w/(product_"block" w_j)
      <= k^(k slash 2) w^(1-k) <= m^(k slash 2).
$
For index one the choice bound is three. For each later index it is at most $4 max(1,1/w_j)$. The product of these bounds also bounds any suffix product, since all factors are at least one. Summing over the levels, including the empty assignment, gives at most
$
    3(m+1)4^(m-1) m^((m-1) slash 2)
$ <lat-nodes>
visits. The product argument here is the quasi-HKZ node estimate of #prior("Zhang", loc: "Appendix A"), with the constant rounded up.

At this stage the adjacent LLL length ratios hold. For the first pair this follows from the successful test. For each adjacent pair in the suffix, projected shortestness implies
$h_(j+1)^2+mu_(j+1,j)^2 h_j^2>=h_j^2$.
Consequently at every visited node
$
    abs(z_j) <= 2^(m slash 2)+1/2 sum_(k>j) abs(z_k).
$
Starting from the empty suffix, each step increases the sum of magnitudes by at most a factor $3/2$ plus $2^(m slash 2)$. Hence each visited integer coefficient has $O(m+1)$ bits. All interval endpoints, including those of empty intervals, have polynomial length by the center and square-root formulas. To verify the rational heights, the centers have denominators dividing products of the denominators in their fixed coefficient rows. These are of polynomial length by the elimination bound. The residual energy is a sum of at most $m+1$ products involving those centers, integer coefficients and the fixed squared lengths. A product of all relevant denominators is still of polynomial length. This bounds each intermediate reduced fraction without compounding a height estimate at every search step.

=== One denominator estimate for all recursive calls <lat-denominator>

#lemma[Mixed minors under projection][
Suppose an initial rational Gram matrix is cleared by $D>=1$. For any sequence of integral basis changes and projections away from the first vector, there is a positive integer $l$ at each stage such that, for the active Gram matrix $M$ and every pair of integral matrices $R,T$ with $k$ columns and the appropriate number of rows,
$
                 l D^k det(R^T M T) in ZZ .
$ <lat-mixed>
Initially $l=1$ works. At a projection with positive pivot $a_0$ one may take $l'=l D a_0$. One may also restrict to an integral subbasis after any projection.
]
#proof[
The initial property follows by scaling each row by $D$. A basis change or restriction is absorbed into both $R$ and $T$. At a projection, pad the two test matrices for the new state with a zero first row, and prepend $e_1$ as a common first column. The resulting mixed minor is $a_0$ times the desired projected minor, by elimination of the leading entry. The old order-$(k+1)$ assertion gives the new order-$k$ assertion. The old order-one assertion gives integrality of $l D a_0$, which is positive. No invertibility of the tested mixed minor was assumed.
]

The point is that one power of $l$ occurs at every order. An estimate using only the denominator of the entries could introduce higher powers of the previous denominator at each projection.

Fix an invocation of the HKZ subroutine with initial rank $N$, common denominator $D$ and entry magnitudes at most the integer $B>=1$. Take the product of the input denominators for $D$ and the maximum of one and the absolute input numerators for $B$. We give bounds depending only on these initial parameters for every recursive input. The vectors of squared length at most $B$ span the ambient real space of the initial lattice because they include the original basis. This remains true under any unimodular integral change of basis, and their projections still span in each projected space. In particular every positive-rank projected lattice encountered has a nonzero vector of squared length at most $B$. The same is true after any further prefix projection in this HKZ recursion, since the child uses the full projected lattice. We make no such inference for a restriction to a sublattice. The alternating quotient below has a separate determinant estimate.

Thus each orthogonal squared length in a returned HKZ basis is at most $B$. At the end of an LLL computation each is at most $2^N B$ by the first-vector bound on the corresponding projected suffix. In the improvement loop the first length starts with this bound and cannot increase. The suffix reduction fixes it, and the other orthogonal squared lengths then satisfy the HKZ bound. The size-reduced columns therefore have squared lengths at most $(N+1)2^N B$.

We must also bound the columns while preparing another suffix call after a failed test. Let $h_1,h_2$ denote the two pre-replacement orthogonal lengths. The failure proves that a shortest vector of the current full lattice cannot be a multiple of the first column. Its projection is nonzero, so $h_2<=lambda_1$ by suffix shortestness. For the planar replacement the first new length satisfies $lambda_1<=h'_1<=h_1$. Preservation of planar area gives
$
     h'_2=(h_1 h_2)/h'_1 <= h_1.
$
The pair is size-reduced and the other actual columns are unchanged. At the optional restart following the search, the fresh LLL restores its bound before the last child call. We have proved that an entry bound for all recursive input, test and output Gram matrices is
$
       C=2(N+1)2^N B.
$
For off-diagonal entries use Cauchy–Schwarz. Projection cannot increase any squared column length.

Along any descending path there are at most $N$ projected calls, each with pivot at most $C$. The mixed-minor lemma shows that the entries in each of these matrices have a common denominator $l D<=(D(C+1))^(N+1)$. This is a uniform polynomial bit bound. In particular the normalization to reduced rationals at any such boundary prevents a carryover of oversized unreduced numerators and denominators.

For completeness, the intervening computations also satisfy a uniform bound. The inverse Gram matrix at each entrance has polynomial bit length by elimination. The coordinate inequality then bounds the integral matrix taking that input to any of its bounded intermediate or output bases. A lifted child update multiplies such a matrix by an identity block extended by the child's bounded change. At a restart it is multiplied by the bounded Bézout completion of an enumerated vector. These products have polynomial bit length, and the congruences formed from them are of polynomial height. Each ensuing LLL, planar or size-reduction computation uses the local polynomial estimate proved above. The bound $C$ is restored at recursive boundaries. This is why a chain of polynomial-time local routines here has one fixed polynomial bit overhead, independent of the level of recursion.

=== Work and active memory <lat-work>

Count one unit for each recursive invocation and each search visit. For rank $m$ let $W_m$ bound this work on every positive definite input of that rank. The work at rank at most two is one in this accounting. For $m>=3$ a valid recurrence is
$
   W_m=1+(4m+5)W_(m-1)+3(m+1)4^(m-1)m^((m-1) slash 2).
$
Indeed there are at most $4m+4$ suffix calls in the loop and one after enumeration. Put $V_m=(32(m+1))^m$. Then $W_m<=V_m$ by induction. The recursive term with $W_(m-1)$ replaced by $V_(m-1)$ is at most $5 V_m/32$. The last term is at most $3 V_m/32$ by $sqrt(m)<=m+1$ and $4<=32$. These bounds leave enough room for the remaining unit. Every unit costs at most a polynomial in the original input length, by the preceding bounds on arithmetic, matrices and local routines. A depth-first traversal retains the data of at most $m$ suspended calls. During a search it retains the current assignment, incumbent, and a stack of at most $m$ remaining coefficient intervals and budgets. Computation of each interval uses additional polynomial scratch space. Completed siblings are discarded. This proves the exact HKZ subroutine proposition.

The coarser clock above is useful for a fixed finite program. A suspended HKZ call retains its local rank, input Gram matrix, current basis change and either the remaining number of tests or a final-return flag. There is one initial dispatch, at most three control transitions per test besides the child, and at most three more for the final call and return. Thus
$
        V_N (3(4N+4)+5)
$
outer transitions suffice at starting rank $N$. A search visits a node, scans its children with one call and one return per edge, and finishes the scan when its counter reaches zero. It takes at most four transitions per node including the edge costs, hence may use the computable clock $4 V_N$. Those transitions are internal to a search. Even if both loops keep the terminal state fixed until their clocks expire, the clocks multiply to $(N+1)^(O(N))$. Only their binary counters are stored. All routine invocations use the current input data and the rank, with no oracle for the number of successful reductions or visited nodes.


== Uniform sizes in the frame construction <lat-outer>

The $r$ uses of the preceding proposition act on successively modified rational lattices. For a single polynomial bound in the original input length, we need to control the size of all those inputs at once.

Write $N=2r$, let $A_0>=1$ bound all absolute numerators and positive denominators of the widths and phase matrix, and let $D_1$ be the product of their denominators and those of the reciprocal widths. Then
$
   D=D_1^4<=A_0^(4(r^2+2r))
$
clears $F^T F$. The reciprocal bound holds because the widths are nonzero. Each entry of $F$ is a product of at most two of the listed numbers up to sign, so the initial Gram entries have magnitude at most $N A_0^4$.

The rank-$m$ state of the frame algorithm has the mixed-minor property for this fixed $D$. Its pivot $a_0$ is the squared length of a shortest vector and is at most $m<=N$ by the state determinant bound. The second congruence fixes that pivot. Passing to the child consists of a projection and a restriction, so the lemma applies with $l'=l D a_0$. Define
$
   P_0=(D(N+1))^N.
$
Inductively $l<=(D(N+1))^(N-m)$ and $l D^m<=P_0$, since each child reduces the rank by two. Hence $l D$ clears all current entries in positive rank, including after any integral congruence.

We next bound the *output* of each HKZ call independently of the incoming basis size. In the reduced basis a leading Gram determinant of order $j<m$ is positive and at least $1/(l D^j)$ by the mixed-minor property. For $j=0$ use the empty determinant. The squared covolume of the suffix projected away from that prefix is the full determinant divided by the leading one, so it is at most $l D^j<=P_0$. Applying the cube bound in the projected space gives
$
       h_(j+1)^2 <= (m-j) P_0^(1 slash (m-j)) <= N(P_0+1)^2.
$
Size reduction therefore bounds every entry of the reduced Gram matrix in magnitude by
$
       B_1=N^2(P_0+1)^2 .
$
The same bound holds for the reduced pairing by the state inequality applied to coordinate vectors. In particular the row used to find the partner coordinate is bounded by $B_1$.

The completion matrix $T$ thus has entries of magnitude at most $(2B_1)^N$. Its inverse and the matrix of the second congruence have entries of magnitude at most
$
       B_2=N! ((2 B_1)^N+1)^N .
$
After that congruence the Gram matrix and the pairing are bounded entrywise by $N^2 B_1 B_2^2$. Projecting decreases the diagonal of the Gram matrix, so Cauchy–Schwarz gives the same bound on its child entries. Restricting the pairing only deletes rows and columns. This proves an entry bound for *all* later state inputs in terms of the original data, since $B_1$ and $B_2$ depend only on $N,D$. Their binary lengths are polynomial in $L$. Together with the common denominator this controls every input to the HKZ subroutine.

Finally consider the lifting phase. The inverse of each state Gram matrix has polynomial bit length. The coordinate inequality bounds every returned integer column since its squared length in that state is at most $E$. It also bounds the unimodular change to the reduced basis since those squared lengths are at most $B_1$. Each lift uses the returned child columns, one rational linear functional, a nonzero rational pivot, one floor operation and the two local changes of basis. All these computations have polynomial bit length. In particular the bound for the next return is established by the squared norm estimate in that state. It does not require repeatedly composing a polynomial bound for products of nested transformations.

=== Completion of the Cartesian reduction theorem

#proof[
The frame construction makes one reduction at each even rank, with a single polynomial input-length bound. Its total cost is at most $(r+1)^(O(r)) L^(O(1))$ bit operations and polynomial space by the exact HKZ proposition. One can retain the polynomial number of state records during descent. The fixed program reconstructs the state of a desired rank by descending again from the input for each successive lift. Identical deterministic choices, including the resolution of ties, reproduce exactly the original states. With the local change computed once per level of a descent, one upward sweep therefore uses at most $1+2+…+r=r(r+1)/2$ local reductions in place of $r$. This polynomial factor preserves both bounds.

The initial depth-$r$ search and the subsequent depth-two searches involve at most
$
       (r+1)^r + m_0(r+1)^2
$
determinant tests. An active search uses only one path, at most $r+2$ saved frames and its current answer. Each saved frame has the same entry bound as the root of that search, since probing uses only rotations. Each accepted segment of the word is a prefix of the final computation when appended to the earlier segments. Hence the bound on prefix growth controls all the intermediate frames, including a final sweep of rotations. The integer selection data, denominators, rational packets and radical list therefore have polynomial storage cost. For a single pass with materialized data, the determinant descent and the application of the selected word take polynomial time. Computing the word and the final basis matrices separately can repeat the initial search and frame construction a constant number of times. The exact transformation, gain and cube estimates proved above give the remaining assertions.
]

The retained sum itself can be traversed using one integer counter per axis. When $r=O(d)$, with $d$ the global dimension schedule, and $L,t$ are polynomial in the global parameter $b$, both the construction cost and the count $(2R(t)+1)^r$ are $2^(O(w))$. Indeed $r log(b+1)=O(w)$ from $d=floor(b/w)+1$ and $w=floor(sqrt(b bits(b)))+1$. Polynomial bit lengths of the endpoints follow from the center bound. Numerical summation still needs an appropriate precision budget for the radical, the retained terms and any external weight.

== Formal correspondence and attribution <lat-formal>

The underlying exact rational implementation of Kannan reduction, including the LLL pass, primitive completion and the reference search order, uses a local MIT-licensed port of #prior("ZhangLean"). For comparison, the port's `ReductionSpec.cost_le` bounds recursive work in rank $m$ by $(32 sqrt(m))^m$. Our computation uses a looser clock to simplify its construction. The two applications of the mixed-minor estimate, the alternating quotient construction, the Fourier word search and the program-level bounds are separate parts of this verification. The application to the common input convention uses the width control $C$ above and the phase bound $abs(A_(j k))<=2$.

In Lean, `Ambient.good` supplies the frame, `Frame.select_spec` controls the ordered word, and `Packet.selected` gives the exact packet identity and axis decay. The truncation and gain estimates correspond to `Packet.cut_error` and `Packet.amplification`. The theorem `ECDLP.RAM.reductionE` supplies fixed programs for the exact word, the final integer basis matrix and its inverse. Its hypotheses require the dimension to satisfy `SmallDim` for the chosen scale and the input data and frame bound to be computable at that scale. It takes nonzero widths and a symmetric matrix $M=Im H=-A$, with a proof of the bound for the actual frame selected from these inputs. The width-based estimate supplies that proof in the application. The fixed-program proof charges the loops on represented data and bounds their live records. The rank-parameterized bit count stated in this chapter is a mathematical estimate for the explicit implementation. The full verification also covers the complete sharp-box calculation, with both complex components at arbitrary requested precision. Its time bound is $U^(C_1 (r+1))$ and its space bound is $U^(C_2)$, where $U$ is the binary request length plus the requested precision and two. The constants are independent of both dimension and precision.

