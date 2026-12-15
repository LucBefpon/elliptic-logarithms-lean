#import "common.typ": *
#let ord = math.op("ord")

= Homogeneous coordinates on the finite curve <geo-finite>

Our calculation uses two realizations of the same rational formulas. Over the target field the formulas detect a subgroup relation. Over a truncated polynomial ring they become finite Laurent sums. We first identify the exact normalization required for this agreement. A change of scale at each individual point would preserve abscissas but could change sums of products of the formulas.

The background is the group law on a long Weierstrass curve #prior("Silverman", loc: "III.1–2") and the normalization and addition laws of elliptic nets #prior("Stange", loc: "§§3–5"). We give the identities and proofs with the signs used here. The argument on the finite curve uses only an odd cyclic subgroup and permits characteristics two and three. Restrictions on an auxiliary prime later serve a different purpose.

== Pair formulas <geo-pairs>

Write the smooth input curve over $K$ as
$
 E: quad y^2 + a_1 x y + a_3 y = x^3+a_2 x^2+a_4 x+a_6.
$
Write $O$ for the identity. Put
$
 b_2 &= a_1^2+4a_2, quad b_4 = a_1 a_3 + 2a_4, quad b_6 = a_3^2+4a_6, \
 b_8 &= a_1^2 a_6 + 4 a_2 a_6 - a_1 a_3 a_4 + a_2 a_3^2 - a_4^2, \
 (lambda,mu,nu,rho) &= -(b_2,b_4,b_6,b_8).
$
The generalized ordinate $Y^(*)(x,y)=2y+a_1 x+a_3$ satisfies
$
 (Y^*)^2 = f(x) := 4x^3-lambda x^2-2mu x-nu, quad
 4rho=mu^2-lambda nu.
$
Set $Y^(*)(O)=0$. The involution $(x,y) mapsto (x,-y-a_1 x-a_3)$ negates this ordinate. At an affine point $Y^*=0$ exactly when that point equals its inverse. The original equation and involution will be used even when $2=0$ in $K$.

We use pairs $A=(e,h)$ in this order, with abscissa $h/e$ when $e$ is a unit. If $B=(u,v)$, define
$
 delta(A,B) &= e v-h u, \
 M(A,B) &= 2 h v (h u+v e) - lambda h v e u \
 &quad -mu(h e u^2+v u e^2)-nu e^2 u^2, \
 N(A,B) &= h^2 v^2+mu h e v u+nu(h e u^2+v u e^2)+rho e^2 u^2.
$
Write $cal(D)(A)=(M(A,A),N(A,A))$. Its coordinates are
$
 cal(D)(e,h) = ( & e(4h^3-lambda h^2 e-2 mu h e^2-nu e^3), \
                  & h^4+mu h^2 e^2+2nu h e^3+rho e^4 ).
$
Here and below the polynomials apply over arbitrary commutative rings. We say that a family $k_v=(e_v,h_v)$ indexed by an additive group obeys the *pair laws* when it is even, $k_0=(0,1)$, $k_(2v)=cal(D)(k_v)$ and
$
 e_(u+v)e_(u-v) &= delta(u,v)^2, \
 h_(u+v)e_(u-v)+e_(u+v)h_(u-v) &= M(k_u,k_v).
$ <geo-pair-laws>
In indexed formulas $delta(u,v)$ denotes $delta(k_u,k_v)$. A further identity, used in the derivation, is $h_(u+v)h_(u-v)=N(k_u,k_v)$. If $e_(u-v)$ is invertible, the pair laws compute $e_(u+v)$ and then $h_(u+v)$. We call this operation differential addition.

== Resolving coincident abscissas <geo-resolve>

Let $G$ be an odd-order subgroup of $E(K)$. For $P in G$ put $K_P=(1,x(P))$ at affine points and $K_O=(0,1)$. Write $d(P,Q)=delta(K_P,K_Q)$. It vanishes precisely when $P=plus.minus Q$, by the two roots of the Weierstrass equation in the ordinate. Define a nonzero scalar
$
 C(P,Q) = cases(
  d(P,Q) & "if" d(P,Q) != 0,
  1 & "if" P=Q=O,
  -Y^(*)(P) & "otherwise".)
$
The final case uses absence of nontrivial two-torsion. Its sign is the convention giving $-2y$ at doubling on the short equation. See the history in #prior("StangeIsog", loc: "§1"). The retention of a scale along with a point, and the ordinary differential addition on distinct abscissas, are closely related to cubical arithmetic #prior("RobertCube", loc: "§§1.4, 4.9"). We give a field calculation that also fixes this scale at coincident abscissas and at the origin on the long equation.

By substitution, $C(P,O)=1$, $C(O,Q)=-1$ for $Q!=O$, $C(P,-Q)=C(P,Q)$ and $C(-P,Q)^2=C(P,Q)^2$.

#lemma[Secants with resolved scale][
Write $K_(P plus.minus Q)=(e_±,h_±)$ and $c=C(P,Q)$. Then
$
 c e_+ e_- &= d(P,Q), \
 c^2 (h_+ e_-+e_+ h_-) &= M(K_P,K_Q), \
 c^2 h_+ h_- &= N(K_P,K_Q), \
 c^2 delta(K_(P+Q),K_(P-Q)) &= Y^(*)(P)Y^(*)(Q).
$
]

#proof[
The first equality holds because an origin in either sum kills the left side, and otherwise both first coordinates equal one. When an input is $O$, substitution gives the other three identities. For instance for an affine input of abscissa $x$ and an origin, $M=2x$, $N=x^2$, and the gap is zero. For two origins these three values are $0,1,0$.

For affine points $(x,y)$ and $(u,v)$ with $x!=u$ put
$
 A(x,y,u,v)=(y-v)^2+a_1 (y-v)(x-u)-(a_2+x+u)(x-u)^2.
$
The numerators of the two abscissas over denominator $(x-u)^2$ are
$A_+=A(x,y,u,v)$ and $A_-=A(x,y,u,-v-a_1 u-a_3)$, by the line law. Their difference $A_--A_+$ factors as $Y^(*)(P)Y^(*)(Q)$. Substitution of the two curve equations into their sum gives $2x u(x+u)+b_2 x u+b_4 (x+u)+b_6=M(K_P,K_Q)$.

To see the product identity in every characteristic, use the following polynomial identity, obtained by collecting powers of $h$ and $v$ in the displayed definitions. For $A=(e,h)$, $B=(u,v)$ and $cal(D)_e$ the first coordinate of $cal(D)$,
$
 M(A,B)^2 - 4delta(A,B)^2 N(A,B) - cal(D)_(e)(A)cal(D)_(e)(B)
 = (mu^2-lambda nu-4rho)(e u)^2 delta(A,B)^2.
$
On the long model the right side vanishes. Subtracting the squared gap from the squared sum gives $4A_+ A_- = 4(x-u)^2 N(K_P,K_Q)$. This is an identity modulo the two monic quadratic equations in $y,v$ over the integer polynomial ring in the coefficients and $x,u$. The quotient is free over that ring with basis $1,y,v,y v$. Cancel $4$ there and then specialize to $K$. This order of operations includes characteristic two.

If $P=Q!=O$, then $P-Q=O$, $c^2=f(x)!=0$, and tangent addition gives
$
 x(2P) = (x^4 - b_4 x^2 - 2 b_6 x - b_8) / f(x).
$
Indeed, substitute the slope $t=frac(3x^2+2a_2 x+a_4-a_1 y,Y^(*)(P))$ in the line law $x(2P)=t^2+a_1 t-a_2-2x$ and reduce $y^2$ using the curve equation. The two displayed polynomials in the fraction are $N(K_P,K_P)$ and $M(K_P,K_P)$. Also $delta(K_(2P),K_O)=1$. This proves all identities at equality. Negating the second point interchanges the two outputs and negates both sides of the gap identity, covering $P=-Q$.
]

#lemma[Resolved cube law][
For $P,Q,R in G$,
$
 C(P,Q+R) C(P,Q-R) C(Q,R)^2
 = C(P+Q,R) C(P-Q,R) C(P,Q)^2.
$
]

#proof[
First form the polynomial in three pairs
$
 cal(H)(A,B,Z) = e_Z^2 N(A,B) - e_Z h_Z M(A,B) + h_Z^2 delta(A,B)^2.
$
It is symmetric. Indeed it is the homogenization, to degree two in each pair, of
$
 a^2 b^2+b^2 c^2+c^2 a^2-2 a b c(a+b+c) \
 +lambda a b c+mu(a b+b c+c a)+nu(a+b+c)+rho
$
in the three abscissas $a,b,c$. This is the third Semaev summation polynomial #prior("Semaev04", loc: "§2") in its long-equation form #prior("KostersYeo", loc: "§2"). Homogenizing as above specifies a polynomial even at the origin. We need a product identity with nonzero factors also at the zeros of this polynomial. By the previous lemma and $e_±^2=e_±$,
$
 cal(H)(K_P,K_Q,K_R)=d(P+Q,R)d(P-Q,R) C(P,Q)^2.
$
Permuting the inputs gives the product on the left of the cube law with the first two factors replaced by ordinary determinants. If both are nonzero the factors on the right are also nonzero, which proves the identity in that case.

Suppose all inputs are nonzero and an outer determinant vanishes. Changing the sign of $Q$ or $R$ leaves the claimed identity unchanged, since $C$ is even in its second argument and its square is even in the first. Reduce to $P=Q+R$. The gap formulas give
$
 d(P,Q-R) C(Q,R)^2 = Y^(*)(Q) Y^(*)(R), \
 d(P+Q,R) C(P,Q)^2 = Y^(*)(P) Y^(*)(Q).
$
Both expressions are nonzero. The missing factors are $-Y^(*)(P)$ and $-Y^(*)(R)$, so the products agree.

If $R=O$ or $Q=O$, the stated rules for $C$ give the identity directly. For $P=O$ and $Q,R!=O$, if $Q != plus.minus R$ both sides equal $C(Q,R)^2$. Otherwise change the sign of $R$ to arrange $Q=R$. Now $2Q!=O$ and both sides are $-Y^(*)(Q)^2$. This exhausts the exceptional cases.
]


== The rank-two normalization <geo-rank>

Take $P_0,Q_0 in G$, with $Q_0 in ⟨P_0⟩$ and $P_0,Q_0,P_0+Q_0 != O$ individually. The repeated input $P_0=Q_0!=O$ is allowed. Put $pi(a,b)=a P_0+b Q_0$ for all $(a,b) in ZZ^2$.

#prop[Resolved signed family][
There are weights $w_v in K^times$ and values $F(v) in K$ with $w_0=1$, satisfying
$
 w_(u+v) w_(u-v) &= C(pi u,pi v) w_u^2 w_v^2, \
 F(v) &= cases(0 & "if" pi v=O, w_v & "otherwise".)
$
The family $k_v=w_v^2 K_(pi v)$ obeys the pair laws and
$
 e_v=F(v)^2, quad delta(u,v)=F(u+v)F(u-v).
$
The three weights at $(1,0),(0,1),(1,1)$ equal one.
]

#proof[
For integers $j,l$ set $c_(j,l)=C(j P_0,l P_0)$. Define $f_0=f_1=1$ and extend in both directions by
$
 f_(j+1) f_(j-1)=c_(j,1) f_j^2.
$
All terms are nonzero, including the values at multiples of the group order. We claim
$
 f_(j+l) f_(j-l) = c_(j,l) f_j^2 f_l^2.
$
Write $A_l$ and $B_l$ for the left and right sides with $j$ fixed. The recurrence gives
$
 A_(l+1) A_(l-1) = c_(j+l,1) c_(j-l,1) A_l^2.
$
For $B_l$ the same equation follows from the recurrence at $l$ and the resolved cube law at $j P_0,l P_0,P_0$. The initial values agree at $l=0,1$, proving the claim for $l>=0$. The case $j=0$ gives $f_(-l)=c_(0,l) f_l$, whence $f_(-l)^2=f_l^2$. Evenness in the second argument of $C$ completes the proof of the claim.

Choose any integer $r$ with $Q_0=r P_0$ in this proof. Put
$
 w_((a,b)) = f_(a+r b) f_r^(-b^2) (f_r/f_(1+r))^(a b).
$
The last two factors are multiplicative quadratic functions. That is, their product $L$ satisfies $L(u+v)L(u-v)=L(u)^2 L(v)^2$, by adding the exponents. The claim for $f$ therefore gives the resolved weight equation. The three stated initial values follow by substitution.

Let $e(P)$ denote the first coordinate of $K_P$. Multiplying the weight equation by $e(pi(u+v))e(pi(u-v))$ gives the signed determinant formula by the first secant identity. The square formula for $e_v$ follows from $e(P)^2=e(P)$. The resolved secant identities, multiplied by $w_u^4 w_v^4$, give the mixed and product laws. At $u=v$ the mixed and product laws together give doubling, since $k_0=(0,1)$. Evenness follows from $w_(-v)=C(O,pi v) w_v$. This also proves $F(-v)=-F(v)$, including at the kernel.
]

The long walk and the scalar $r$ are used only in proofs. All subsequent finite computations use the following public window. The window calculation is defined on arbitrary input points by using $K_O=(0,1)$ and taking the totalized field inverse of zero to be zero. The guarantee that this gives the normalized family is restricted to the hypotheses of the proposition. The finite search uses its final group equality test to reject false answers on inputs outside the subgroup.

#lemma[Four adjacent indices][
For any $v in ZZ^2$, the pair $k_v$ is computable from the pair laws and the three normalized pairs using $O(1+log(1+norm(v)_infinity))$ field operations and the same number of elementary operations on indices of that bit length.
]

#proof[
Use a window at $c in ZZ^2$ containing the four values $k_(c+d)$ for $d in {0,1}^2$. Recurse once to the window at $floor(c/2)$, componentwise. Both halves $a=ceil((c+d)/2)$ and $b=floor((c+d)/2)$ lie in it. The difference $a-b$ is binary. For zero difference use doubling. Otherwise $k_(a-b)$ is one of the three normalized pairs and its first coordinate is one, so differential addition gives $k_(c+d)$.

Begin at $c=v$. After $1+floor(log_2 (max(1,norm(v)_infinity)))$ descents the center is in $lr({-1,0})^2$, and all four required indices have coordinates of absolute value at most one. The only extra pair up to simultaneous negation is the difference of the two basis vectors. Use differential addition with the *sum* as known difference, by negating the second argument. This works even when the difference represents $O$. The recursion has one child at each step and uses a bounded number of field operations per step. Centers may be obtained by signed binary shifts. Storing all centers uses polynomial space in the index bit length.
]

== Relation to the symmetry of elliptic nets <geo-net>

Here we identify which parts of the normalization already occur in the theory of nets. This comparison is independent of the proof of the reader. The construction of an elliptic net by an integral change of indices and a quadratic scaling is classical #prior("Stange", loc: "Props. 3.4, 4.3") #prior("LauterStange", loc: "Thm. 3"). In our case the index change sends $(a,b)$ to $a+r b$. The singleton and pair correction is exactly the product of the last two factors in the definition of $w$. We check directly that this description still gives a net when the two input points coincide.

Write $Lambda=ker pi$ and $N=ord(P_0)$, so $N>=3$ is odd. For $lambda' in Lambda$ set
$
 chi_(lambda')(v)=frac(w_(v+lambda'),w_v w_(lambda')).
$
This is a character in $v$. In fact, writing $h$ for the integer image of $lambda'$ under the index change above gives $h P_0=O$. The quotient $t_j=frac(f_(j+h),f_j)$ satisfies $t_(j+1)t_(j-1)=t_j^2$ by the recurrence at $j+h$ and $j$. Thus $t_j=f_h lr((t_1/f_h))^j$ for all integers $j$. The correction from the two quadratic factors contributes a character too, since subtracting their exponents at $v$ and $lambda'$ from the exponents at $v+lambda'$ gives bilinear forms. This proves the assertion. Translating first by $lambda'$ and then by $mu' in Lambda$ gives
$
 w_(lambda'+mu')=w_(lambda') w_(mu') chi_(lambda')(mu'), quad
 chi_(lambda'+mu')(v)=chi_(lambda')(v)chi_(mu')(v).
$
It follows also that $F(v+lambda')=w_(lambda') chi_(lambda')(v) F(v)$, including when both sides vanish.

For completeness, the full net recurrence is
$
 sum_"cyc" F(a+b+s) F(a-b) F(c+s) F(c)=0,
$
with the cyclic sum over $a,b,c$. For $s=2u$ its terms are
$delta(a+u,b+u)delta(c+u,u)$ and the cyclic permutations. Their sum vanishes by expansion of the determinants. For general $s$ replace $s$ by $s+lambda'$ with $lambda'=N s$. The resulting shift $s+lambda'$ is even. Each product acquires the same nonzero factor $w_(lambda')^2 chi_(lambda')(a+b+c+2s)$, so the original identity follows as well.

The symmetry theorem of Akbary, Bleaney and Yazdani #prior("ABY", loc: "Thm. 1.12") treats a net with zero subgroup of index at least four. For $N>=5$ its quadratic multiplier $xi(lambda')$ is exactly $w_(lambda')$. Indeed for $v in.not Lambda$ the ratio $D(v)=frac(F(v+lambda'),F(v))$ is defined and nonzero, as is $D(2v)$ since $N$ is odd. The expression $frac(D(v)^2,D(2v))$ gives $xi(lambda')$ by that theorem and $w_(lambda')$ by our computation. In particular this weight at a zero has a precedent even though the net value itself loses the weight. For $N=3$ the same ratio calculation applies directly to our family without invoking the theorem. The hypotheses then force $Q_0=P_0$, which the preceding construction permits. The subsequent formulas will propagate this multiplier using polynomial operations even at a zero, without requiring a routine to locate that zero first.

== Arbitrary rank from signed seeds <geo-grid>

Let $I$ be a linearly ordered set of $m$ axes with standard vectors $b_i$. Fix an integral linear map $A:ZZ^I arrow.r ZZ^2$. Pull the preceding pairs, weights, and functions back along $A$, writing $pi$ also for $pi compose A$ when the argument belongs to $ZZ^I$. A vector is *small* if it is nonzero and all its coordinates belong to $lr({-1,0,1})$. Impose the hypothesis
$
 pi(v) != O quad "for every small" v.
$
The group argument will arrange this condition or settle the query separately. The condition refers to the signed combinations of distinct axes. It contains no restriction on the later large indices.

Write $(X_i,Y_i)$ for the ordinary affine coordinates of $pi(b_i)$, and let
$
 c_i=e_(b_i), quad c_(i j)=e_(b_i+b_j) quad (i != j).
$
Use the four-cell computation at the corresponding images under $A$. Entries $c_(i i)$ may also be read, though the formulas below use only distinct pairs. Symmetry holds for all $c_(i j)$, since both accesses have exactly the same index. For computation outside the hypotheses, an axis representing $O$ supplies the placeholder $X_i=1,Y_i=0$, using the second coordinate of $K_O$ and ordinary ordinate zero. Under the signed hypothesis the values $c_i,c_(i j),X_i-X_j$ are nonzero for $i!=j$. The assertion about the abscissas uses both signed combinations $b_i plus.minus b_j$. We need only
$
 k_(b_i)&=(c_i,c_i X_i), \
 k_(b_i+b_j)&=(c_(i j),c_(i j) frac(A_("sec")(X_i,Y_i,X_j,Y_j),(X_i-X_j)^2)),
$
where $A_"sec"$ is the line numerator $A(x,y,u,v)$ of the secant lemma. The first coordinates are the chosen weights squared, and the second coordinates follow from the ordinary line law. A negative pair follows by differential addition using the positive pair as known difference. Every seed and its denominator is thus a fixed rational formula in the five curve coefficients and these data.

#lemma[Signed split and halving][
All the pulled-back pairs are given by rational formulas whose only new denominators are first coordinates and determinants at specified small indices. For $norm(v)_infinity <= 2^l$ the formula depth in bounded-arity steps is at most $m+2+l$. Each fixed pair or triple update counts as one such step.
]

#proof[
For three vectors $a,b,c$ put $z=a+b+c$. The signed determinant law gives
$
 e_z delta(a,b-c) &= delta(a+b,c) delta(a+c,b), \
 delta(z,b) delta(a,c) &= delta(a+b,b+c)e_(a+c).
$
For the first identity the factors on each side are $F(z)^2 F(a+b-c) F(a+c-b)$. For the second they are $F(a+2b+c) F(a-c) F(a+c)^2$. Call these the *triple laws*.

If the support of a signed vector $z$ has at least three elements, let $b,c$ be the first two signed singletons in their fixed order, and let $a$ be the remaining vector. The seven pairs required are those at
$
 a, b, c, a+b, a+c, b+c, b-c.
$
Each has smaller support. The denominators of the two equations are units since the vectors $a plus.minus (b-c)$ and $a plus.minus c$ are small. Solve first for $e_z$, then for $delta(z,b)$, then set $h_z=(e_z h_b-delta(z,b))/e_b$. The last denominator is a unit since $b$ is small. The empty vector and supports of size one and two were handled above. This proves the bound $m+2$ in the signed case by induction on support size.

For $l>0$ split an arbitrary vector as $v=a+b$ using ceiling and floor halves. Both have norm at most $2^(l-1)$. If $a=b$ double directly. Otherwise $a-b$ is a nonzero binary vector and its first coordinate is invertible. Use its signed formula and the two smaller recursive formulas for differential addition. This adds one level per bit. The proof works over a commutative ring whenever the pair and triple laws hold, the indicated seeds match, and the specified denominators are units. In particular no division by a large-index coordinate has entered.
]

== An odd multiplier at the origin <geo-odd>

Fix a base pair $(e,h)$. We give three integral polynomials $B_j,H_j$ and $J_M$, indexed respectively by $j>=0$ and by positive odd $M$. Their purpose is to separate a base factor that may vanish. Start with
$
 (B_0,H_0)=(0,1), quad (B_1,H_1)=(1,h).
$
Write $P_j=(e B_j,H_j)$. For $j>=1$ set
$
 B_(2j)&=B_j (4 H_j^3-lambda H_j^2 e B_j
              -2 mu H_j e^2 B_j^2-nu e^3 B_j^3), \
 H_(2j)&=N(P_j,P_j).
$
For $M=2j+1$ put
$
 J_M=B_(j+1)H_j-H_(j+1)B_j.
$
This gives $J_1=1$. For $j>=1$ set
$
 B_M=J_M^2, quad H_M=M_("red")(P_(j+1),P_j)-B_M h,
$
where $M_"red"$ is the mixed polynomial $M(P_(j+1),P_j)$ with one formal factor $e$ removed from every term. More precisely, use an indeterminate $E$ in place of $e$ in the first components $E B_(j+1),E B_j$, divide the resulting polynomial in $E$ by $E$, and specialize $E=e$. This defines the formula also when $e=0$. In these formulas the letter $M$ without arguments denotes the integer multiplier.

#lemma[Polynomial odd quotient][
When $(e,h)=k_v$ in a family satisfying the pair laws, and multiplication by $e$ is injective, $P_j=k_(j v)$ and
$
 e J_M = delta((j+1)v,j v) quad (M=2j+1).
$
Independently of regularity, at $e=0$ one has
$
 H_j=h^(j^2), quad B_j=j^2 h^(j^2-1) quad (j>=1), quad
 J_M=M h^((M^2-1)/2).
$
Moreover $J_M$ is homogeneous of degree $(M^2-1)/2$ in $(e,h)$.
]

#proof[
For even indices the pair assertion follows by doubling. At an odd index above one, the first differential relation gives $e e_(M v)=e^2 J_M^2$. Cancel one $e$, then apply the mixed relation and cancel $e$ a second time. This yields $P_M=k_(M v)$ and the determinant formula follows by expansion. The induction is well founded because both half indices are smaller at every noninitial odd step.

For $e=0$ the even recurrence reads $B_(2j)=4 B_j H_j^3$, $H_(2j)=H_j^4$. At the odd step the two determinant terms have common power $h^((M^2-1)/2)$, with coefficients $(j+1)^2$ and $j^2$. Their difference is $M$. The coefficient of $h^(M^2)$ in the new second component is $2((j+1)^2+j^2)-M^2=1$. This proves the stated specialization, including $M=1$ directly. The same induction assigns degrees $j^2-1$ to $B_j$ for $j>=1$ and $j^2$ to $H_j$. Indeed both arguments of the mixed form have the indicated homogeneous degree, the form is of degree two in each argument, and removal of $e$ decreases the total by one. The determinant has degree $(j+1)^2+j^2-1=(M^2-1)/2$. The formulas have bounded branching and depth $O(1+log M)$.
]

For the finite family, whenever $pi v!=O$, the signed law and the lemma give $F(v)J_(M)(k_v)=F(M v)$ by cancelling $F(v)$. When $pi v=O$ this equality is still true, since both sides are zero. The additional information at a zero comes from the weight equation. There $C(O,O)=1$, so
$
 w_(j v)=w_v^(j^2) quad (j>=0).
$
To check this, use the weight equation at $j v,v$ and induction, dividing by the nonzero previous weight. At such a vector $k_v=(0,w_v^2)$, hence
$
 w_v J_(M)(k_v)=M w_(M v).
$
Neither formula requires the integer $M$ to be invertible in the field.

== Local marker equations <geo-marker>

Use the following three polynomial reads for arbitrary indices and a fixed shift $g$,
$
 E_2 (v)=e_(2v), quad B_(g)(v)=delta(v+g,v-g), quad
 cal(O)_(M)(v)=J_(M)(k_(2v)).
$
Write $phi(v)=F(2v)$, $alpha=phi(g)$. Then $E_2 (v)=phi(v)^2$ and $B_(g)(v)=alpha phi(v)$, with no normalization imposed on $alpha$. Define the three join coefficients by
$
 Delta(x,y)&=B_(g)(x-y+2g) E_2 (g), \
 L(x,y)&=B_(g)(x+2g) E_2 (y-g), \
 R(x,y)&=-B_(g)(y-2g) E_2 (x+g).
$

#prop[Ordinary and kernel equations][
At all indices,
$
 phi(x)cal(O)_(M)(x)&=phi(M x), \
 Delta(x,y) phi(x+y)&=L(x,y)phi(x)+R(x,y)phi(y).
$
Suppose $pi(2x)=pi(2y)=O$ and $pi(2g),pi(4g)!=O$. Then $Delta(x,y)!=0$ and
$
 w_(2x)cal(O)_(M)(x)&=M w_(2 M x), \
 L(x,y) w_(2x)&=Delta(x,y) w_(2x+2y)=R(x,y) w_(2y).
$
]

#proof[
The multiplier statements were proved above. The determinant definition and $e_v=F(v)^2$ give
$
 delta(a,b)F(c)^2=delta(a,c)F(b)^2-delta(b,c)F(a)^2.
$
Take $X=2x$, $Y=2y$, $Z=2g$ and substitute $a=X+Z$, $b=Y-Z$, $c=Z$. Expand each determinant by the signed law and multiply by $F(Z)$, obtaining the ordinary join.

On the kernel, the resolved equation at $X+Z,Z-Y$ gives
$
 F(X-Y+2Z)w_(X+Y)=C(pi Z,pi Z) F(X+Z)^2 F(Z-Y)^2.
$
Indeed the points of the two arguments are both $pi Z$, and that of their sum is $pi(2Z)$. Thus all replacements of weights by $F$ in this display occur away from the kernel. Also $Delta=F(X-Y+2Z)F(Z)^3!=0$. Multiply the display by $F(Z)^3$. Applying the same display with $Y=0$ identifies the result with $F(X+2Z)F(Z)F(Z-Y)^2 w_X=L w_X$. Applying it with $X=0$ gives $F(2Z-Y)F(Z)F(X+Z)^2 w_Y=R w_Y$, using oddness. These equalities establish the kernel join without any limiting argument.
]

For scalar children $i,j$ apply the equations at $x=i v$, $y=j v$. More generally, an algorithm may supply vectors $x_j$ in a larger lattice with $A x_j=j v$ only for the indices requested by the tree. The reads agree term by term with the scalar-child reads after applying $A$, since all joins use sums and differences and the pairs are pulled back. No relation $x_j=j x_1$ in the larger lattice is required.
