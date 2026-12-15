#import "common.typ": *

== A worked order box <ver-worked>

The following small calculation separates three operations that are easy to conflate. They are ordinary polynomial evaluation, multiplication in a truncated ring and reduction to the input field. The file #raw("Review/tests/independent/jet_box.py") reproduces it with #prior("PythonFlint"). It forces a single box in a case where the group algorithm would have settled the order by a small-prime calculation. We keep only the active axis. There are no joins, the seed has unit scale and direct polynomial formulas allow us to take the clearing factor to be one.

Let $z^2=2$ over $FF_(19)$. This gives a quadratic extension since $2^9=-1$ there. Put
$
 A=17+6z, quad B=1+3z, quad y^2=x^3+A x+B, quad G=(3,1+z).
$
The point satisfies the equation and $4A^3+27 B^2=7+12z!=0$. The tangent has slope three. Its third intersection also has abscissa $3^2-2 dot 3=3$, so $G$ has order three. Set $P=2G$, with half $P'=G$. Use $n=3$, one digit in radix five and candidates $j=1,2,3$ for the first positive annihilator. Thus $j$ here stands for $r+1$ in @marker-lattice.

*An independent polynomial calculation.* Begin with $k_1=(1,X)$, $X=3$, and put $k_2=cal(D)(k_1)$. In the short model the odd quotient at three is
$
 J_3(e,h)=3 h^4+6A e^2 h^2+12B e^3 h-A^2 e^4 .
$
For an explicit check of tripling, put $W=J_3(1,X)$ and
$
 g=X^6+5 A X^4+20 B X^3-5 A^2 X^2-4 A B X-8 B^2-A^3 .
$
Then $k_3=(W^2,X W^2-8(X^3+A X+B)g)$ by the odd recurrence. The three marker values are $J_3(cal(D)(k_j))$. Replacing $z$ by the indeterminate $Z$ and lifting the displayed integers gives
#block[
  #set text(size: 10pt)
  #table(columns: (0.55fr,1.7fr,1.4fr,1.45fr), align: center,
    inset: (x: 4pt, y: 4pt), stroke: none, table.hline(stroke: 0.45pt),
    table.header([$j$],[Degree in $Z$],[Weight in $K$],[Prefix sum in $K$]),
    table.hline(stroke: 0.25pt),
    [1],[8],[0],[0],
    [2],[32],[0],[0],
    [3],[72],[$4+5z$],[$4+5z$],
    table.hline(stroke: 0.45pt))
]
The total polynomial has seven negative coefficients. Its largest coefficient in absolute value has 392 bits. A bound on the sum of the absolute values follows by replacing every subtraction by addition in the formulas and using $X=3,A=23,B=4$ as input bounds. This gives 418 bits. For example the second component of doubling is bounded by $(h^2+23 e^2)^2+32 h e^3$ on nonnegative input bounds $e,h$.

*Passing through the deformation.* Assign weights $1,2,3$ to $X,A,B$, respectively. The two components of $k_j$ have weights $j^2-1,j^2$. Hence $J_3(k_(2j))$ has weight $16j^2$. The $Z$-degree is at most half this weight and the deformation degree at most the weight, by the degrees of the three input paths in @geo-nodes. Take $H=144$, which retains even the coefficient at degree 144. This is a direct bound for the example.

For the first sixteen primes above $2^28$, evaluate at $Z=0,dots,72$. The product of these primes has 449 bits. At *every* one of the 1168 samples the lifted point fails the curve equation. Construct the chart of @geo-match with first anchor and initial argument equal to a multiplicative generator. With $U$ the lifted argument and $L_1=(r e(U))^(-1)$ the singleton factor, compare each direct polynomial in the path parameter with
$
 L_1^(16j^2) U^(-4j) R_3(U^(4j)).
$
This is the odd-read formula of @geo-gates. The two sign branches have equal values in this example, so the ordinate weights sum them back to this value. All coefficients through order 144 agree. Summing the coefficients at this stage gives the required sample. Evaluating the short representatives of $L_1$, $U$ and $R_3$ at one *before* powering and multiplying gives a wrong result in all 3504 comparisons. Interpolation in $Z$, the signed reconstruction of @recover and then reduction by $z^2=2$ give the displayed prefixes. There is also one extra singular endpoint test per prime.

*Exercising all four rectangles.* For a shorter coefficient check take $H=2$, $Z=0$, $ell=2281$ and $gamma=7$. This truncation only checks the three low coefficients. At that precision the representatives are
$
 V_0=1+957 S, quad U=7+1811 S+579 S^2, quad L_1=498+581 S+1759 S^2 .
$
The four boxes including $j$ have $81,81,126,126$ points. Use all 414 terms. A row contributes a monomial $S^d V_0^d (-1)^i U^k L_1^w$ before the external factor $c$ or $-c$. The largest absolute unit exponent is 156. With a common shift 157, a degree bound for @laurent-polynomial is
$
 2+6 dot 157+max_(d,i,k,w) lr({d+157+d+2(314+k+w)}) = 2277 < ell-1 .
$
Here the maximum is over the four boxes. The inverse of each nonconstant unit is represented by a polynomial of degree at most two. The three nodes $1790,1791,2173$ are zeros of positive-power representatives and have zero contribution. At all other nonzero scalars count the single integer label of @laurent-label. Extracting the three coefficients gives $(1069,920,1971)$, in agreement with the direct polynomial sum. Replacing the inverse representatives by pointwise reciprocals and skipping zeros instead gives $(1964,1149,1244)$.

At scalar $1275$ in the fourth box, there are 124 distinct labels among 126 terms. Subtracting the minimum leaves a range from zero to 29132. A complex ball calculation checks the doubled-label inversion with $58265$ frequencies. It also checks the signed-integer rounding for two multiplicities, two and zero. This diagnostic stores short arrays and uses Newton iteration, polynomial interpolation and a dense discrete Fourier transform. It tests arithmetic identities and specified failure cases. The proof of the uniform resource bounds is separate.
