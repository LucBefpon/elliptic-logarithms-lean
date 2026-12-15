#import "common.typ": *
#let red = math.op("red")
#let rate = math.op("rate")

= A single integral lift for a box <clear>

Fix one box $cal(B)$ and one of the trees of @marker. Its inputs at the target are the tuple $cal(E)$ of @geo-pool. Besides the five long Weierstrass coefficients this tuple contains $X_i,Y_i,c_i,c_(i j)$. A *model* for the formulas consists of such data over a commutative ring $R$ and a family of pairs $k_v$ indexed by $ZZ^I$. Use the cubic coefficients of @geo-pairs computed from the five $a_j$. Require all the pair laws there, the two triple laws of @geo-grid, and agreement with the singleton and positive-pair seeds there. Require $e_v$ for every small $v$ and $X_i-X_j$ for every $i!=j$ to be units. The first pair law then makes every determinant inverted in the signed recipes a unit, since its square is a product of two such first coordinates. We have constructed the finite model under the point promises, and auxiliary models on every branch in @geo-align. Write $f_R (x)$ for the expanded marker using the actual pairs of a model over $R$. In the finite model this is $f(x)$. In the auxiliary models it is computed using @geo-gates.

The task is to transfer a *sum* of values. Clearing each term by an unrelated multiplier would make it difficult to evaluate that sum in the auxiliary models. Clearing by a product over the whole digit box could require an exponential number of factors in $b$. We give uniform bounds for one multiplier obtained from the short signed vectors alone.

== One common denominator <clear-common>

Use integral formulas in $cal(E)$ built from addition, multiplication, negation and literals $0,1,2,3,4$. The mass of a formula is its number of input and literal occurrences, with repetitions counted. Negation preserves mass. For addition and multiplication masses add. Put
$
 W=P_"pool", quad L_0=20m+54, quad
 k=5w+23, quad l=2w+9,
$
$
 j_0=8+9(m+2+k), quad
 j_*=j_0+9l+3+5d, quad A_0=2^(j_*),
$
$
 B_*=2^(L_0+1+2 j_*)=2^(38m+18k+18l+10d+113).
$ <clear-budget>

#theorem[Simultaneous clearing][
The polynomial $W$ has a formula of mass at most $2^(L_0)$ and is a unit on every model. For each valid digit vector $x$ there is an integral formula $G_x$ of mass at most $B_*$ such that, simultaneously on all models,
$
 G_x (cal(E))=W(cal(E))^(A_0) f_R (x).
$ <clear-identity>
The exponent and the formula for $W$ are independent of $x$.
]

#proof[
We give two calculations with the same arithmetic-depth accounting. Call an input a level-zero quantity. Negation preserves the level. Addition and multiplication take two inputs of levels at most $j$ to level $j+1$. Raising a bound to a larger level is allowed. The handling of inverses will be specified in each calculation.

First use the unreduced fractions of @geo-pool, exchanging the numerator and denominator when taking an inverse. At level $j$, both entries have mass at most $2^(2j)$. Indeed an addition at worst uses four earlier entries for the new numerator, a multiplication uses two, and inversion costs no levels. This bound concerns integral expressions even when we justify their ratios only on models.

Here is the depth accounting used in both calculations. Inversions of $e_v$ for small $v$ and of the squared gaps can be taken at the same level as their operands. For a determinant $delta(a,b)$ with $a plus.minus b$ small we allow two further levels. The second calculation below explains why this suffices. All numbers in the right column of the table after the first line are additional levels above a common bound for the inputs to the indicated operation.

#align(center)[
  #table(columns: (1fr, auto), align: (left, center), inset: (x: 5pt, y: 3.2pt), stroke: none,
    table.hline(stroke: 0.45pt),
    table.header([Operation], [Level bound]),
    table.hline(stroke: 0.25pt),
    [Cubic coefficients, singleton and positive-pair seeds], [8 from the inputs],
    [Determinant], [2],
    [Doubling, or the mixed polynomial $M$], [7],
    [Differential addition], [9],
    [Triple laws with solved second component], [8],
    [Even or odd ladder step of @geo-odd], [9],
    table.hline(stroke: 0.45pt))
]

For the first line, the four $b$-invariants are sums of at most five products of at most four entries. In the secant numerator form the two differences at level one. Each term in $v^2+a_1 v u-(a_2+X_i+X_j)u^2$ with $u=X_i-X_j$, $v=Y_i-Y_j$ has level at most three. Add the terms, then multiply by the inverse squared gap and the initial weight. For doubling the cubic in the first component has four terms of level at most three, and the outer multiplication adds one more level. In the second component and in $M$, each of the four terms has level at most four by grouping powers into squares and using the displayed factorizations of @geo-pairs. The stated seven levels suffice. In differential addition, the squared determinant times an inverse has level four. Multiply by the second component at the difference, subtract from $M$, and multiply by the same inverse, reaching level nine.

For the triple laws the two inverse determinants are available at level four. Each solved right side, for $e_z$ and $delta(z,b)$, uses a product of two level-two or lower entries followed by an inverse factor. Each therefore has level at most five. Solving for $h_z$ costs three further levels. In the even ladder step first form $(e B_j,H_j)$ at level one. Use the cubic and the second component of doubling, keeping $B_j$ in place of $e B_j$ outside the cubic in the first component. For the odd step the squared determinant giving $B_M$ costs three levels. In $M_"red"$ the four terms have levels at most five. They are the four terms of $M$ with the two first components replaced by the corresponding $B$'s and additional factors $1,e,e^2,e^3$, respectively. Form these powers in parallel in the formula tree and multiply within the individual terms. Three additions and the final subtraction give at most nine levels. These counts also apply when one operand is zero.

The signed recipes therefore use at most $j_s=8+9(m+2)$ levels by @geo-grid. Each factor in $W$ has mass at most $2^(2 j_s)$. Its $3^m+m^2<=2^(2m+1)$ places include the identity factors. Multiplying the factors, with an initial one if desired, costs mass at most $2^(2 j_s+2m+2)=2^(L_0)$. All are units by @geo-pool.

For the second calculation say that $u$ is represented at level $j$ if
$
 W^(2^j) u quad "has an integral formula of mass at most" quad 2^(L_0+1+2j)
$
in all the models. The power of $W$ alone fits this bound by repeated squaring. All inputs and literals are represented at level zero. An inverse needed for a small first coordinate or a squared gap is also represented at level zero. In the product for $W$, replace the corresponding numerator by its unreduced denominator. The result is exactly $W$ times the desired inverse, of mass at most $2^(L_0+1)$. If the same value occurs several times, replace just the specified occurrence.

A level may be raised by multiplying the representing formula by $W^(2^j)$. For addition, add the two formulas at level $j$, then multiply by $W^(2^j)$. For multiplication, multiply the two level-$j$ formulas. The mass increases by a factor at most four and the new power is $W^(2^(j+1))$. Negation is immediate. Finally,
$
 delta(a,b)^(-1)=delta(a,b) e_(a+b)^(-1) e_(a-b)^(-1)
$
by the first pair law, so a determinant inverse in the signed step requires at most two levels beyond that determinant. This proves the promised arithmetic rules for the second calculation. This substitution is made in the cleared formulas. The unreduced fractions defining $W$ still use the original exchange of entries. Even if one of $a plus.minus b$ has the same support size as the vector under construction, the replacement simply uses the numerator and denominator already fixed in the first calculation. It makes no recursive call in the second calculation.

Now each pair queried in @marker-forms is represented at level $j_0$, by the depth bound there and @geo-grid. A join gate needs at most three more levels. For $M=2j+1<=D$ the final determinant of the odd ladder uses entries at $j$ and $j+1$, both at most $2^l$. For an index at most $2^u$, $u>0$, each recursively needed index is at most $2^(u-1)$, since an even index needs only its half. At $u=0$ the initial entries suffice. Thus every step gate fits at level $j_0+9l+2$. Starting from a common level $j_0+9l+3$, allow $3d$ levels for each product and $2d$ for the sum, including the respective initial one and zero. This gives $j_*$.

Every polynomial operation in the construction was the same for all the models. For a fixed input one can carry it out in the direct product of the target model and the finitely many branch models used in the reconstruction, then project the formula to each component. In particular the same integral expression works over the target field and over rings of jets of different auxiliary characteristics. The direct product is used only in the proof.

For precision about the quantifiers, the product argument works for every set-indexed family. If no common formula of the bounded mass worked in all models, choose for each candidate formula a model on which it fails. The syntax trees form a set, so this is a set-indexed family. Apply the product argument to the family. The resulting formula succeeds on its own chosen counterexample, a contradiction. This proves the simultaneous assertion without taking a product over the class of all rings. The family and universal versions are formalized in #raw("ClearPublic") and #raw("ClearUniform").
]

== Ordinary ordinates and an integral reduction <clear-ordinate>

The initial ordinate $Y_i$ and the remaining inputs will be lifted independently. Their integral lifts need not satisfy any curve equation. We impose the monic relation *before* evaluating those lifts. For any tuple $cal(E)$ over a commutative ring put
$
 a'_i &= -(a_1 X_i+a_3), \
 b'_i &= X_i^3+a_2 X_i^2+a_4 X_i+a_6, \
 R_(i,0)&=1, quad R_(i,1)=Y_i, quad
 R_(i,j+2)=a'_i R_(i,j+1)+b'_i R_(i,j).
$
On each monomial replace the entire power $Y_i^j$ by $R_(i,j)$ for every $i$, leaving the other variables unchanged. Extend by linearity and write the result as $red(G;cal(E))$. This evaluation commutes with homomorphisms of coefficient rings. It need not respect multiplication of the formulas after an arbitrary specialization.

#lemma[Two specializations][
On the target tuple, $red(G;cal(E))=G(cal(E))$. On the independent paths of @geo-nodes, reduced modulo $S^(H+1)$, it equals
$
 sum_(sigma in lr({+,-})^I)
 lr((product_i omega_i^(sigma_i))) G(cal(E)_sigma),
$ <clear-signs>
where $cal(E)_sigma$ uses the selected ordinary root $y_i^(sigma_i)$ at each axis. The first assertion holds also in characteristic two.
]

#proof[
On the target curve, $Y_i^2=a'_i Y_i+b'_i$ gives $R_(i,j)=Y_i^j$ by induction. On the paths, each sequence $(y_i^±)^j$ satisfies the same recurrence and the weighted sum of its two versions starts with $1,overline(Y)_i$, as proved in @geo-signs. It therefore equals $R_(i,j)$ for every $j$. Multiply the identities for all axes and distribute, then sum with the integer coefficients of the monomials. This calculation applies to the whole expression, including its clearing factors.
]

== Degree and coefficient bounds <clear-height>

We need simultaneous control of the degree of the deformation and the signed integer coefficients associated with the field basis. Define
$
 rate(u,m) = 4+4u+2(16(u+1)+1)m .
$
All size bounds here are nonnegative integers. A polynomial has size bound $u$ if its degree is at most $u$ and, in the integer case, every coefficient has absolute value at most $2^u$. Zero is allowed. We will also use the degree-only version over arbitrary coefficient rings.

#lemma[Linear cost in the mass][
If each input has size bound $u$ and $G$ has mass at most $B$, the reduced evaluation has size bound $rate(u,m)B$.
]

#proof[
Negation preserves the bound. Two entries of bound $s$ add with bound $s+1$. Entries of bounds $s,t$ in the indicated order multiply with bound $2s+t$. Indeed each coefficient of the product has at most $s+1<=2^s$ summands of magnitude at most $2^(s+t)$. The rules also hold for the degree alone. The constant one has bound zero, and each allowed literal has bound two.

Set $v=8(u+1)$. Each $a'_i,b'_i,Y_i$ has bound $v$. For example, $X_i^3=X_i (X_i X_i)$ and $a_2 (X_i X_i)$ have bound $5u$, followed by at most three additions in forming $b'_i$. The recurrence gives bound $(2v+1)j$ for $R_(i,j)$ by induction, placing $a'_i,b'_i$ on the left. For a monomial consisting of at most $B$ variable occurrences, the product of the non-ordinate factors has bound $2u B$ by multiplying each additional factor on the left. The product of the $m$ reduced ordinate powers has bound $2(2v+1)m B$. Combining the products costs at most $(4u+2(2v+1)m)B$.

It remains to include the integer multiplicities of the monomials. A formula of mass $s$ expands into a signed list of at most $4^s$ monomials, each of length at most $s$, counting a literal $j$ as $j$ copies of the empty monomial. Products concatenate monomials, and at a sum use $4^h+4^k<=4^(h+k)$ for $h,k>=1$. Thus $2B$ extra bits would suffice for the integer coefficients of the final sum. Allowing $4B$ as in the stated bound covers this and also the structural calculation with literals left unexpanded. The degree of a sum never exceeds the largest degree of its terms.
]

*The two budgets.* Lift every element of $K$ in the tuple to its coefficient polynomial in $ZZ[Z]$, using the least nonnegative prime-field representatives. Call the resulting tuple $cal(E)^"int"$. Its entries have bound $b$, since $p<=2^b$ and the extension degree is at most $b$. Define the proof polynomial and the two budgets
$
 P(Z) &= sum_(x in cal(B)) red(G_x;cal(E)^"int"), \
 H &= rate(2,m) B_* + 1, quad
 J = l d + rate(b,m) B_* .
$ <clear-budgets>
We have $deg P<=J$ and $abs([Z^j]P)<=2^J$ for every $j$, since the box has at most $2^(l d)$ elements. Reducing its coefficients modulo $p$ and sending $Z$ to the input basis generator $alpha$ gives
$
 P(alpha)= W(cal(E))^(A_0) sum_(x in cal(B)) f(x)
 quad "in" K .
$ <clear-target>
This follows by the target specialization and the simultaneous clearing theorem. In particular this evaluation has exactly the required agreement with zero.

For the other budget, choose a prime $ell$ satisfying @geo-room and the size requirements in @geo-nodes. The range $C<ell<N$ specified below ensures these conditions. Reduce the integer tuple modulo $ell$ and evaluate $Z$ at $z in FF_ell$. The resulting tuple has symmetric $c_(i j)$, because the target coordinates at equal indices are equal and the same canonical polynomial was used. Use these arbitrary scalar entries as endpoints of the degree-at-most-two paths $cal(E)(S)$ in @geo-nodes. The ordinary polynomial
$
 P_z (S) = sum_(x in cal(B)) red(G_x;cal(E)(S))
$
has degree below $H$, and $P_z (1)=P(z)$ in $FF_ell$. Neither the defining polynomial for the input field nor the endpoint curve has to stay irreducible or smooth modulo $ell$. Only the indicated operations in integer polynomials and the explicitly checked unit conditions at $S=0$ are used.

All of $B_*,A_0,H,J$ and the mass bound on $W$ are $2^(O(w))$, since $m<=4d$, $k,l=O(w)$ and $log(b+1)=O(w)$. Their descriptions by the displayed expressions have polynomial bit cost. The coefficients, monomial expansions and products in the proof can be far larger. No such arrays are stored.

*Lean correspondence.* The two interpretations of arithmetic are in #raw("ClearBudget"), #raw("ClearArithmetic") and #raw("ClearRecursion"). #raw("ClearPool") through #raw("ClearPublic") handle the shared product and simultaneous identity. #raw("ClearStream") relates the polynomial product to evaluation on arbitrary scalar labels. #raw("LiftCollect"), #raw("LiftOrdinate"), #raw("LiftMeasure") and #raw("LiftSize") give the reduction and size bounds. The formal mass argument applies the monomial evaluation by structural induction, with the same allowance of four extra bits per input or literal.
