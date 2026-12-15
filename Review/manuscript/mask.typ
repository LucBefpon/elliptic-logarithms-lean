#import "common.typ": *
#let ind = math.bb([1])
#let rk = math.op("rank")
#show <lat-mask-lower>: set math.equation(numbering: "(1)")

= A limitation of fixed masks for duplicating variables <lat-mask>

One might try to evaluate an arbitrary quadratic box sum using the bilinear box algorithm of #prior("Zhang", loc: "Proposition 4.1") as follows. Duplicate the variables, replace quadratic monomials by bilinear ones and insert a short approximation to the indicator that the two copies agree. We show a limitation of this proposal. Even if we require only small absolute error in the *final sum*, any fixed expansion of the kind specified below has many terms. This discussion is independent of the upper bound.

Let $C={1, dots, B}^r$, $e(t)=exp(2 pi i t)$ and $Delta(x,y)=ind_(x=y)$. A *bilinear mask with $m$ terms* is a function
$
 W(x,y)=sum_(j=1)^m c_j ind_(U_j)(x) ind_(V_j)(y)
    e(x^T L_j y + p_j^T x + q_j^T y + t_j)
$
on $C times C$, where $U_j,V_j$ are integer subboxes with arbitrary axis-parallel sides, the phases are rational, and the $c_j$ are arbitrary complex coefficients. A fixed mask can depend on $r,B$ and the chosen frequency modulus $M$. All of its data must remain the same as the test frequencies vary. We can also hold fixed a multiplier $F(x,y)$ of modulus one, for example another bilinear character.

For a label vector $T(x,y)$ of length $s$ and integer frequencies $a in {0,dots,M-1}^s$, define the error
$
 E_a = sum_(x,y in C) (W(x,y)-Delta(x,y)) F(x,y)
       e lr((frac(a^T T(x,y),M))).
$
Thus the second term evaluates the desired phase on the diagonal. We use two test families,
$
 T_1 (x,y)&=(x,(x_i y_i)_(1<=i<=r)),\
 T_2 (x,y)&=(x+y,(x_i y_j + y_i x_j)_(1<=i,j<=r)).
$
In the first family the extra linear term lies entirely on the first copy. In the second family the two copies receive equal linear terms. Both test phases are bilinear plus linear terms, and their diagonal restrictions are quadratic. Matrix entries in the second family are listed in any fixed order, with repetitions allowed.

#theorem[Size of a fixed mask][
Let $k>=1$ be an integer, $B>=16 k^2$. Suppose $abs(E_a)<=1/2$ at every frequency.
+ For $T_1$ and $M>=B^2$ one has $k^r<=2m$. This conclusion also holds for the larger class in which the $j$th term for fixed $x$ is any scalar times any character in $y$ restricted to $V_j$. The scalar and the character may depend arbitrarily on $x$. The subbox $V_j$ remains fixed.
+ For $T_2$ and $M>=2B^2$ assume also $F(x,y)=F(y,x)$. Then $k^r<=4m$ for bilinear masks.

It suffices in both cases to bound the absolute real-part error by $1/4$ at two constant phases, zero and one quarter of a turn, with the same mask.
]

== Rank estimate near a variable center <lat-mask-rank>

We adapt the standard multilevel Toeplitz rank test #prior("KPRO", loc: "(2.1)") to variable rectangular supports. For the larger class extend $W$ by zero outside $C$ in $y$. Put $N=B^r$. For every integer $h>=1$ we claim
$
  sum_(x,y in C) abs(W(x,y)-Delta(x,y))^2 <= epsilon^2,
  quad epsilon>=0
  quad ==> quad
  (1-epsilon) N h^r <= m(B+4h^2)^r .
$ <lat-mask-lower>
Put $J={0,dots,h-1}^r$. For $x in C$ form the complex matrix
$
 A_x (u,v)= W(x,x+u-v), quad u,v in J.
$
The same matrix formed from $Delta$ is the identity. For every fixed $u$, the map $v mapsto x+u-v$ is injective. The sum of absolute errors in that row is at most
$
 d_x = sum_(y in C) abs(W(x,y)-Delta(x,y)).
$
If $d_x<1$, the matrix has trivial kernel. Indeed, on any nonzero vector choose a coordinate of maximal modulus. At this coordinate the contribution from $A_x-I$ has smaller modulus than the chosen entry. Consequently $rk(A_x)>=(1-d_x)h^r$ for all $x$, since the right side is nonpositive for the remaining centers. Cauchy–Schwarz gives $sum_x d_x<=N epsilon$.

Fix one term and write its right box as the product of half-open integer intervals $[l_i,b_i)$. Mark coordinate $i$ if
$
 x_i in [l_i-h,l_i+h) union [b_i-h,b_i+h).
$
Unmarked coordinates have constant interval membership throughout the shifts $x_i+u_i-v_i$. The character splits as $chi(u)chi(x-v)$. Two rows agreeing in their marked coordinates are therefore scalar multiples of one common vector. The rank contribution is at most the product over coordinates of $h$ for a marked coordinate and $1$ otherwise. There are at most $4h$ marked choices for each $x_i$. Summing the product over $x$ gives at most $(B+4h^2)^r$ for this term. Summing over terms and combining with the lower bound proves the claim. For $epsilon=1/2$ and $h=2k$, the hypothesis $16k^2<=B$ gives $B+4h^2<=2B$, hence $k^r<=2m$.

== Deducing the error hypothesis <lat-mask-parseval>

#proof[
Set $z(x,y)=(W(x,y)-Delta(x,y)) F(x,y)$. Finite character orthogonality gives
$
 frac(1,M^s) sum_a abs(E_a)^2 =
 sum_(t in (ZZ slash M ZZ)^s)
   abs(sum_(T(x,y) equiv t) z(x,y))^2 .
$
Expanding the square pairs labels with equal residues. All entries lie in ${1,dots,M}$, so congruence implies equality.

For $T_1$ the labels determine the ordered pair, since each $x_i$ is positive. The right side is the squared error in @lat-mask-lower, so the first assertion follows.

For $T_2$ replace $W$ by $(W(x,y)+W(y,x))/2$. The errors are unchanged by the symmetries of $F$, $Delta$ and $T_2$. This replacement uses at most $2m$ terms, since transposing a bilinear box term again gives such a term. The labels now determine the unordered pair. To see this, write $s_0=x+y$ and $v=x-y$. The labels give
$
 v v^T=s_0 s_0^T-2(x y^T+y x^T).
$
This outer product gives $v$ up to sign. Unless it vanishes, take a square root of a positive diagonal entry and divide the corresponding row by that root. Together with $s_0$, either sign recovers the same unordered pair.

For the symmetrized mask, $z$ is constant on each label class. Its squared class sum is at least the sum of its squared moduli there. Applying @lat-mask-lower to the symmetrized mask gives $k^r<=4m$. Finally $abs(E_a)<=abs(Re E_a)+abs(Re(i E_a))$ proves the version with real tests.
]

== Scope of the obstruction <lat-mask-scope>

Take $k=floor(sqrt(B)/4)$ for large $B$. For $r$ of order $sqrt(frac(b,log b))$ and $log B$ of order $sqrt(b log b)$, the lower bound on $m$ is $2^(Omega(b))$. Thus generating one oracle call per mask term already exceeds the target time. An implicit representation could still admit faster evaluation.

This proof leaves open masks chosen anew from the tested coefficients, different changes of variables, and representations with additional large summation blocks on both sides. In particular it gives no time lower bound for unrestricted use of a bilinear subroutine. The Lean theorems `ECDLP.Mask.obstruction`, `ECDLP.Mask.symmetric_obstruction` and their real-part variants prove the finite inequalities.
