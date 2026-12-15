#import "common.typ": *

= Finite theta identities over a nilpotent ring <geo-theta>

Let $R$ be a commutative ring with identity, $H>=0$, and $tau in R$ with $tau^(H+1)=0$. We call $tau$ the nome. The arguments of the functions below are units. Powers with exponent zero have value one, including at a zero nome. Use the signed triangle numbers $t(a)=frac(a(a-1),2)$ for $a in ZZ$, $t_(+)(r)=frac(r(r+1),2)$ for $r>=0$, and $epsilon(a)=(-1)^a$. These halves are taken in the integers.

For $j>=0$ put
$
 E_j=product_(r=1)^j (1-tau^r), quad
 P_(j)(u)=product_(r=1)^j (1-u tau^r), quad c=E_H^(-3).
$
All these values are units because the factors have nilpotent differences from one. Define
$
 D(u)&=P_(H)(u^(-1))P_(H)(u) E_H^(-2), quad Theta(u)=(1-u)D(u), \
 R_(M)(u)&=lr((sum_(k=0)^(M-1) u^k))D(u^M)D(u)^(-1) quad (M>=1).
$
In particular $Theta(u)R_(M)(u)=Theta(u^M)$ and $R_(M)(1)=M$. The multiplication equation alone can lose information at a zero divisor. We will use the displayed definition of $R_M$ throughout.

The first identity below is a finite Jacobi product formula. The reciprocal used in its proof is related to the classical partial-fraction expansion of the reciprocal theta product. See #prior("DLMF", loc: "§20.5") and #prior("CDG", loc: "Thm. 1.1, case k = 1"). We derive the identities by finite sums so that passage to rings with nilpotents, the value at $u=1$, and the sizes of the resulting boxes are explicit.

== The four rectangles <geo-rectangles>

The same expansion appears in #prior("ZhangChinese", loc: "Lemma 4.3 and (4.11), p. 12"). In the first line of that identity, put the triangle index equal to $i+j+e$ and the signed index equal to $i-j$. These substitutions cover the triangle by the two parities. The omitted terms beyond the cutoffs below are multiples of $tau^(H+1)$. The accompanying Lean proof #prior("ZhangECScope", loc: "ECIdentity/Boxes.lean") also works with nilpotents and avoids division by theta values. We give the finite proof for use across different jet lengths.

#theorem[Finite Laurent expansions][
Write $J=[-H-1,H+1] inter ZZ$ and $I_H=[0,H] inter ZZ$. Then
$
 Theta(u)=c sum_(a in J) epsilon(a) tau^(t(a)) u^a.
$
For $M>=1$ let $C_e$ for $e=0,1$ and $A_+,A_-$ denote the following four sums,
$
 C_e &= sum_(i,j in I_H) sum_(k=0)^(M-1)
  epsilon(i+j+e) tau^(t_(+)(i+j+e)) u^(M(i-j)+k), \
 A_± &= sum_(a in J) sum_(r=1)^H sum_(j in I_H)
  epsilon(a+r) tau^(t(a)+t_(+)(r)+r j) u^(M a+lambda_(±)(j)), \
 lambda_(+)(j)&=j, quad lambda_(-)(j)=-j-1.
$
Then
$
 R_(M)(u)=c(C_0+C_1+A_+-A_-).
$
Every range is independent of the other indices in its sum. A sum over an empty interval is zero. Every power of the nome is a nonnegative integer-valued quadratic, and every Laurent exponent is affine in the summation indices.
]

#proof[
*Coefficient shifts.* Extend $f(j)=E_j^(-1)$ by zero at negative integers. Thus $(1-tau^j) f(j)=f(j-1)$ for $j>=0$, including $j=0$. Take integers $m,n>=0$ and a function $v:ZZ arrow.r R$. Define
$
 a_(m,n,k)&=epsilon(k) tau^(t(k)) f(m+k)f(n-k), \
 S_(m,n)(v)&=sum_(k=-m)^n a_(m,n,k)v(k).
$
The coefficient is zero outside the interval in the sum. The two elementary shifts are
$
 (1-tau^(m+n+1))a_(m,n+1,k)&=a_(m,n,k)-tau^n a_(m,n,k-1), \
 (1-tau^(m+n+1))a_(m+1,n,k)&=a_(m,n,k)-tau^(m+1)a_(m,n,k+1).
$
For the first put $A=m+k$, $B=n+1-k$. Inside the enlarged support $A,B>=0$, and the two terms on the right have multipliers $1-tau^B$ and $tau^(B)(1-tau^A)$ relative to the common coefficient $a_(m,n+1,k)$. This uses $n+t(k-1)=B+t(k)$. Their sum is the claimed factor. For the other shift use $A=m+1+k$, $B=n-k$ and multipliers $1-tau^A$ and $tau^(A)(1-tau^B)$, since $m+1+t(k+1)=A+t(k)$. The zero extension handles either endpoint.

Summing the first shift yields
$
 (1-tau^(m+n+1)) S_(m,n+1)(v)
 =S_(m,n)(v)-tau^n S_(m,n)(k mapsto v(k+1)).
$
The second shift gives the corresponding formula with $m+1$ on the left, $tau^(m+1)$ in the second term, and $v(k-1)$. For $v_(u)(k)=u^k$ these recurrences starting at $S_(0,0)=1$ give
$
 S_(m,0)(v_u)&=P_(m)(u^(-1))f(m), \
 S_(m,n+1)(v_u)&=(1-u) P_(m)(u^(-1))P_(n)(u) f(m+n+1).
$
To obtain the second formula without the factor $1-u$, define $J_(u)(0)=0$ and $J_(u)(k+1)=J_(u)(k)-u^k$ for all signed $k$. The first shift gives
$
 (1-tau^(m+n+1)) S_(m,n+1)(J_u)
 =(1-tau^n) S_(m,n)(J_u)+tau^n S_(m,n)(v_u).
$
At $n=0$ the term involving $J_u$ on the right vanishes. For the next steps use the just-proved product and $1-tau^n+tau^(n)(1-u)=1-u tau^n$. Induction gives
$
 S_(m,n+1)(J_u)=P_(m)(u^(-1))P_(n)(u) f(m+n+1).
$

*Truncation.* If $a>=0$ and $a+j>=H$, then $tau^a f(j)=tau^a f(H)$. For $j<0$ both sides vanish. Otherwise changing one factor at a time between $j$ and $H$ has no effect after multiplication by $tau^a$, since the first omitted power is zero. Use this with $m=H$, $n+1=H+1$ and $a=t(k)$, recalling $t(k)>=-k$ and $t(k)>=k-1$. Both factors $f$ in the coefficient can be replaced by $f(H)$. Also $f(2H+1)=f(H)$. Multiplying the product formulas by $f(H)$ now gives the expansion of $Theta$, with the extra left endpoint of weight zero, and
$
 D(u)=c sum_(l=0)^H epsilon(l) tau^(t_(+)(l)) sum_(v=-l)^l u^v.
$
For the latter formula group the two terms $k=-l$ and $k=l+1$. Their triangle numbers agree, their signs are opposite, and $J_(u)(-l)-J_(u)(l+1)=sum_(v=-l)^l u^v$.

*Reciprocal.* Put $d_(m,n,k)=a_(n,m,-k)$ and use the functions
$
 F_0=1, quad F_r=(1-u)/(1-u tau^r), quad
 F_(-r)=tau^r (1-u^(-1))/(1-u^(-1)tau^r) quad (r>0).
$
Each denominator is a unit, even at $u=1$. On $-m<=k<=n$ the identities
$
 (1-u tau^n)F_k&=(1-tau^(n-k)) F_k + tau^(n-k)(1-u), \
 (1-u^(-1)tau^m) F_k&=(1-tau^(m+k)) F_k + tau^(m)(1-u^(-1))
$
follow directly in the three sign cases. For example the difference of the two coefficients of $F_k$ in the first row is $tau^(n-k)-u tau^n$. For $k>=0$ it gives the required term by the formula for $F_k$. For $k=-r<0$ it equals $-u tau^(n)(1-u^(-1) tau^r)$, giving the same conclusion. For the second row the difference is $tau^(m+k)-u^(-1)tau^m$. When $k>=0$ factor out $-u^(-1)tau^m$ and when $k=-r$ factor out $tau^(m-r)$.

Set $L_(m,n)=sum_k d_(m,n,k) F_k$ over its finite support. Multiplying the first row by $d_(m,n,k)$ and summing gives $(1-u tau^n)L_(m,n)=L_(m,n-1)$ for $n>=1$. Indeed the first term lowers $n$ by one, and the remaining sum is
$ (1-u)tau^n sum_k a_(m,n,k)=0 $
by the product at $u=1$, using $t(-k)=t(k)+k$ inside the nonnegative exponents. The second row gives $(1-u^(-1)tau^m)L_(m,n)=L_(m-1,n)$ for $m>=1$, using $sum_k d_(m,n,k)=0$. As $L_(0,0)=1$ we obtain
$
 P_(m)(u^(-1))P_(n)(u)L_(m,n)=1.
$
At $m=n=H$ the terms at $k=plus.minus r$ both have a factor $tau^(t_(+)(r))$ after inclusion of $F_k$. Since $t_(+)(r)>=r$, replace both $f$ factors by $f(H)$. Multiply by $E_H^2$ to get $D(u)^(-1)$. For $r>0$ expand the unit denominators as geometric sums through index $H$ and use $1-u^(-1)=-u^(-1)(1-u)$. This gives
$
 D(u)^(-1)&=1+(1-u)B(u), \
 B(u)&=sum_(r=1)^H epsilon(r) tau^(t_(+)(r))
     sum_(j=0)^H tau^(r j) (u^j-u^(-j-1)).
$

*Rectangular ranges.* The definition of $R_M$ now reads
$
 R_(M)(u)=lr((sum_(k=0)^(M-1)u^k)) D(u^M)+Theta(u^M) B(u).
$
The second term gives precisely the two side sums. In the first use $l=i+j+e$, $v=i-j$. Indeed $l+v,l-v$ have the same parity $e in {0,1}$. Subtract $e$ and halve them to recover $i,j>=0$. Thus each pair $l>=0$, $abs(v)<=l$ occurs once. Extend the bounds on $i,j$ independently through $H$ because terms with $l>H$ vanish. This gives the two central sums and proves the theorem.
]

== A cubic from the finite theta product <geo-cubic>

For units $U,V$ put
$
 T(U)=-U^(-1)Theta(U^2), quad e(U)=T(U)^2, quad
 D_0 (U,V)=T(U V)T(U/V).
$
Directly $T(1)=0$ and $T(U^(-1))=-T(U)$, since $D(u)=D(u^(-1))$. Thus $D_0$ is alternating and invariant under inversion of either argument.

The next relation is Weierstrass' three-term theta identity in multiplicative notation, with a common normalization factor #prior("Koornwinder", loc: "(1.1)"). We give a proof by finite reindexing.

#lemma[Alternating kernel][
For any units $U,V,W,Z$,
$
 D_0 (U,V)D_0 (W,Z)+D_0 (V,W)D_0 (U,Z)+D_0 (W,U)D_0 (V,Z)=0.
$
]

#proof[
In fact, for any further unit $A$, set
$
 f_(A)(U)&=sum_(i in J) tau^(i(i+1)) A^(2i+1) U^(4i+2), \
 g_(A)(U)&=sum_(i in J) tau^(i^2) A^(2i) U^(4i).
$
Multiplying the finite theta series gives
$
 T(U V A) T(U/V)=c^2(f_(A)(U) g_(A)(V)-g_(A)(U) f_(A)(V)).
$
Indeed, the term at $a,b$ has sign $epsilon(a+b)$, nome exponent $t(a)+t(b)$, and powers $2a+2b-2,2a-2b,2a-1$ of $U,V,A$. Split the lattice into $(a,b)=(i+j+1,i-j+1)$ and $(i+j+1,i-j)$. These are the even and odd sums, with inverse coordinates obtained by adding and subtracting, adjusting the indicated constants and halving. In the first class the sign is positive and the nome exponent is $i(i+1)+j^2$. In the second the sign is negative and the exponent is $i^2+j(j+1)$. The powers of the three units give exactly the products displayed above. The reindexing loses no terms, as a nonvanishing term satisfies $t(a)+t(b)<=H$ and in the new variables the same inequality forces $i,j in J$. Conversely $t(a)+t(b)<=H$ forces $a,b in J$. At $A=1$ the kernel is a scalar times a two-by-two determinant. Its three-term identity follows by expanding and cancelling the terms in pairs.
]

Assume anchors $A,B$ with $e(A),e(B),D_0 (A,B)$ units. Define
$
 h(U)=frac(D_0 (A,U),e(A)), quad k(U)=(e(U),h(U)).
$
Then $k(1)=(0,1)$ and $h(A)=0$. Applying the alternating identity at $A,U,V,1$ yields
$
 delta(k(U),k(V))=D_0 (U,V).
$
The two pairs of scalars $(h(A)e(A), e(A)^2)$ and $(h(B)e(B), e(B)^2)$ form a basis of $R^2$, since their determinant is $-e(A)e(B)D_0 (A,B)$.

#prop[Homogeneous theta chart][
There are coefficients $(lambda,mu,nu,rho)$ obtained by constant-size interpolation in the two anchors such that $k(U)$ obeys the pair and triple laws, in multiplicative notation. The product law holds and $4rho=mu^2-lambda nu$. At a unit argument with $e(U)$ invertible put
$
 x(U)=frac(h(U),e(U)), quad Y^(*)(U)=-frac(T(U^2),e(U)^2).
$
These values satisfy $(Y^*)^2=f(x)$. For $a=x(U)$, $b=x(V)$, $d=x(U V)$ all defined, one has
$
 (4(a+b+d)-lambda)(b-a)^2=(Y^(*)(V)-Y^(*)(U))^2.
$
]

#proof[
The determinant formula gives $e(U V)e(U/V)=D_0 (U,V)^2$. It also gives both triple laws by the signed calculation with $F=T$. Consider
$
 H_0 (U,V,W)=D_0 (U V,W)D_0 (U/V,W).
$
It is symmetric in the three arguments. Swapping $U,V$ leaves it unchanged by inversion invariance. Swapping $V,W$ simply permutes the four factors $T(U V^(plus.minus 1)W^(plus.minus 1))$, taking the signs independently.

As a form in $h(W),e(W)$ the coefficient of $h(W)^2$ in $H_0$ is $e(U V)e(U/V)=D_0 (U,V)^2$. Subtract the homogeneous form of
$
 a^2 b^2+b^2 d^2+d^2 a^2-2a b d(a+b+d)
$
in the three pairs. Its leading coefficient in the last argument is $(h(U)e(V)-e(U)h(V))^2$, as required. The remainder is a linear combination of $h(W)e(W)$ and $e(W)^2$. Symmetry gives the analogous property separately in the other two arguments. Each such linear combination is uniquely determined by its two values at $A,B$. Interpolate successively in all three arguments. The result is a symmetric trilinear form on the indicated two-coordinate vectors, since the two basis vectors in every argument are the same. Its eight coefficients fall into four classes according to the number of first entries. Name them $lambda,mu,nu,rho$ in order of decreasing count. This adds exactly the homogenization of
$
 lambda a b d + mu(a b+b d+d a)+nu(a+b+d)+rho.
$
Thus $H_0 (U,V,W)=cal(H)(k(U),k(V),k(W))$ with these coefficients. The argument uses no polynomial identity principle on the set of unit arguments. After the leading term has been removed, equality of the remaining coefficients follows from the two-by-two invertible system.

Expanding $H_0$ by the determinant identity, the coefficients of $-h(W)e(W)$ and $e(W)^2$ are respectively
$
 h(U V)e(U/V)+e(U V)h(U/V), quad h(U V)h(U/V).
$
They therefore equal $M(k(U),k(V))$ and $N(k(U),k(V))$. Putting $V=U$ and using $k(1)=(0,1)$ gives doubling and, on division by $e(U)^4$ when permissible, the asserted cubic. The signed gap is
$
 delta(k(U V),k(U/V))=T(U^2)T(V^2).
$
Squaring and using the mixed and product identities proves
$
 M(k(U),k(V))^2-4 D_0 (U,V)^2 N(k(U),k(V))=e(U^2)e(V^2).
$
The polynomial identity in the secant lemma, at the two anchors, now gives $mu^2-lambda nu-4rho=0$ because $(e(A)e(B)D_0 (A,B))^2$ is a unit.

Finally subtract the signed gap from the mixed identity, then divide by $(e(U)e(V))^2$. Since $e(U V)e(U/V)=D_0 (U,V)^2$, this gives
$
 2d(b-a)^2+Y^(*)(U)Y^(*)(V)=2a b(a+b)-lambda a b-mu(a+b)-nu.
$
Substitute the two cubic equations in the squared difference of the ordinates to obtain the stated secant equation. This proof requires no inverse of $e(U/V)$.
]


== Change of coordinates <geo-change>

Let $s$ be a unit, $r=s^(-1)$ and $z$ arbitrary. An affine change of abscissa $x'=s x+z$ is effected on the normalized pairs by
$
 (e',h')=(r e,h+z r e).
$
This fixes $(0,1)$ and multiplies each determinant by $r$. Use the coefficients
$
 lambda' &= s lambda+12 z, \
 mu' &= s^2 mu-s lambda z-6 z^2, \
 nu' &= s^3 nu-2s^2 mu z+s lambda z^2+4z^3, \
 rho' &= s^4 rho-3s^3 nu z+3s^2 mu z^2-s lambda z^3-3z^4.
$
For verification, substitute these values in $f,M,N$. With primes denoting the new polynomials, collecting powers of $z$ gives
$
 f'(s x+z)&=s^3 f(x), \
 M'(A',B')&=r M(A,B)+2z r^2 delta(A,B)^2, \
 N'(A',B')&=N(A,B)+z r M(A,B)+z^2 r^2 delta(A,B)^2.
$
For the last equality, expand the two new second coordinates in $N'$ and sort the terms by $h_A^i h_B^j$. The coefficients at $(2,2)$, $(2,1)$ and $(2,0)$ are respectively $1,2z r e_B,z^2 r^2 e_B^2$. At $(1,1)$, $(1,0)$ and $(0,0)$ the coefficients are
$
 (mu-z r lambda-2z^2r^2)e_A e_B, quad
 (nu-z r mu)e_A e_B^2, quad
 (rho-z r nu)e_A^2 e_B^2,
$
with the other cases given by symmetry. These are precisely the three terms of the displayed expression. Thus the pair laws persist, including doubling on the diagonal. The first-coordinate scaling and determinant scaling give a common factor $r^2$ on each side of either triple law. Furthermore the new defect $mu'^2-lambda'nu'-4rho'$ is $s^4$ times the old one. If $k^2=s^3$, replacing $Y^*$ by $k Y^*$ preserves the cubic and secant equations, since the factor $4(a+b+d)-lambda$ scales by $s$.

Put
$
 cal(A)=lambda^2+24mu, quad cal(B)=-lambda^3-36lambda mu-216nu.
$
The changes give $cal(A)'=s^2 cal(A)$ and $cal(B)'=s^3 cal(B)$. When $12$ is a unit these are the two coefficients of the short model in the convention
$
 x_"short"=x-lambda/12, quad y_"short"=(Y^*)/2, quad
 y_"short"^2=x_"short"^3-cal(A)/48 x_"short"+cal(B)/864.
$
In particular two quadruples satisfying $4rho=mu^2-lambda nu$ are equal if $lambda,cal(A),cal(B)$ agree, by determining $mu,nu,rho$ in that order.

There is a second type of scaling, indexed by the lattice. Given units $L_(i j)$, multiply both coordinates at $v$ by
$
 L(v)=product_(i,j in I) L_(i j)^(v_i v_j).
$
The product is over *ordered* pairs. It has $L(0)=1$, $L(-v)=L(v)$, $L(2v)=L(v)^4$ and $L(u+v)L(u-v)=L(u)^2 L(v)^2$. These identities preserve the pair laws by homogeneity. The scale equalities for the triple laws, with $d=a+b+c$, are
$
 L(d)L(a)L(b-c)&=L(a+b)L(c)L(a+c)L(b), \
 L(d)L(b)L(a)L(c)&=L(a+b)L(b+c)L(a+c).
$
Each follows by expanding the integer bilinear exponent of a fixed $L_(i j)$. We never have to take square roots of these units.

== The first jet <geo-jet>

We determine the linear terms of the finite chart directly. Assume $12$ is a unit and $tau^2=0$. Write $d(U)=U-U^(-1)$ and $b(U)=d(U)^2$. In this subsection $b(U)$ has no connection with a bit length. The product formula gives
$
 T(U)=d(U)(1-tau b(U)), quad e(U)=b(U)-2tau b(U)^2.
$
Indeed $D(U^2)=1+tau(2-U^2-U^(-2))$. Define
$
 h_0 (U)=1-2tau b(U)+tau b(U)^2.
$
If $a=b(U)$ and $b=b(V)$, then
$
 d(U V)d(U/V)=a-b, quad b(U V)+b(U/V)=a b+2a+2b.
$
Consequently $D_0 (U,V)=(a-b)(1-tau(a b+2a+2b))=e(U)h_0 (V)-h_0 (U)e(V)$. Taking $U=A$, the first anchor, shows $h_0 (V)=h(V)+frac(h_0 (A),e(A))e(V)$. Thus $h_0$ amounts to a translation of the anchored chart.

#lemma[Initial coefficients][
In the translated chart $(e,h_0)$ the four coefficients are $(-1,10tau,4tau,tau)$. In particular the anchored and translated charts have
$
 cal(A)=1+240tau, quad cal(B)=1-504tau,
$
and the short abscissa equals $1/12+b(U)^(-1)+tau b(U)$ whenever $b(U)$ is a unit.
]

#proof[
For $b=b(U)$ we have $b(U^2)=b^2+4b$. Insert the proposed coefficients and $(b-2tau b^2,1-2tau b+tau b^2)$ in $cal(D)$. The two components are
$
 b^2+4b - 2tau(b^4+8b^3+16b^2), quad
 1+tau(b^4+8b^3+14b^2-8b),
$
which are exactly $(e(U^2),h_0 (U^2))$.

To see that this check uniquely determines the coefficients, suppose two quadruples give the same doubles at the anchors. Write their differences as $u,v,w,z$ in order. Dividing the two equalities of coordinates by the fourth power of the respective unit first coordinate gives
$
 u x^2+2v x+w=0, quad v x^2+2w x+z=0
$
at both anchor abscissas $a,b$ in the translated chart. Their difference $a-b$ is a unit. Subtracting gives $u(a+b)+2v=0$, $v(a+b)+2w=0$, and substitution gives $w=u a b$. Thus $u(a-b)^2=0$, whence $u=0$ and then $v=w=z=0$. The chart already obeys its translated doubling law, proving the asserted quadruple. The invariants now follow by substitution and translation invariance. Finally $h_0/e=b(U)^(-1)+tau b(U)$, and the short shift adds $1/12$.
]

= A low-degree path and scalar coefficient access <geo-path>

The path is chosen separately at each auxiliary prime and each value of the coefficient-lifting variable. Only its endpoint is prescribed. This freedom is important. An endpoint can have zero denominators, a singular curve, or ordinates unrelated to its abscissas. We shall work near a different, explicitly controlled initial tuple. In particular evaluation at $S=1$ always refers to an ordinary polynomial of bounded degree. There is no evaluation homomorphism at one on a truncated ring.

== A finite inverse <geo-inverse>

We begin with a coefficient formula. Over characteristic zero it can also be read off from the quotient of two instances of Lagrange inversion #prior("Gessel", loc: "Thm. 2.1.1, (2.1.4)"). The following elementary argument applies in all characteristics and divides by no summation index.

#lemma[Nilpotent implicit solution][
Let $R$ be any commutative ring, let $z^(H+1)=0$ in $R$, and let $Psi in R[V]$. For a polynomial $G$ define
$
 cal(S)(G)=sum_(j=0)^H z^j [V^j](G(V)Psi(V)^j).
$
Then $cal(S)(1)$ is a unit and $y=frac(cal(S)(V),cal(S)(1))$ satisfies $y=z Psi(y)$ and $y^(H+1)=0$.
]

#proof[
The constant coefficient of $V G$ vanishes. Shift all other terms down one position, using $z^(H+1)=0$ for the final term. The result is $cal(S)(V G)=z cal(S)(Psi G)$. Also $cal(S)(1)=1+z a$ for some $a$, a unit by a finite geometric sum. For any $G,L$ form
$
 D(G,L)=cal(S)(G L)cal(S)(1)-cal(S)(G)cal(S)(L).
$
Write $G=G(0)+V G_1$. Linearity kills the contribution of the constant and the shift identity gives $D(G,L)=z D(Psi G_1,L)$. After $H+1$ steps the result is zero. Hence $frac(cal(S)(G),cal(S)(1))$ is multiplicative and fixes the scalars. It is evaluation at $y$. Apply the shift identity with $G=1$ to get the equation and then nilpotence. If $u$ is a second solution, $y-u=z(y-u)a'$ for some $a'$ by polynomial subtraction. Invertibility of $1-z a'$ forces equality.
]

For $H=0$ the solution is zero directly. Suppose now that $H>=1$. Given $F(V)=F(0)+V D(V)$, assume $F(0)^(H+1)=0$ and $D(0)$ a unit. Use
$
 z=-F(0), quad i=D(0)^(-1), quad
 Psi(V)=i sum_(k=0)^H (1-i D(V))^k.
$
Since $1-i D(V)$ is divisible by $V$, the geometric sum gives $D(y)Psi(y)=1$ at the nilpotent $y$ above. Thus $F(y)=0$. The degree-$H$ representative of $F$ suffices, as $y^(H+1)=0$. The solution is unique among elements whose $(H+1)$-st power vanishes, since each such root solves the fixed point equation.

== Access without storing jets <geo-access>

Let $L=bb(F)_ell$ be a prime field and $J_H=L[S] \/ (S^(H+1))$, with $H>=1$. For a jet, the coefficient at an index above $H$ is defined to be zero. Fix
$
 M_0=H^2+H(H+2H^2).
$
We require room for the following scans and interpolation degrees,
$
 H+4<=ell, quad max((H+4)H,1+H^3,(H+1)M_0)<ell-1.
$ <geo-room>
The single inequality $8(H+4)^4<ell-1$ suffices. A jet is a unit if and only if its constant coefficient is nonzero. The analogous assertion holds in $J_(H)[V] \/ (V^(H+1))$, with the constant in $V$ required to be a unit of $J_H$. This follows by factoring off the constant and applying a geometric sum to the nilpotent remainder.

For a polynomial $P$ of degree below $ell-1$ over any $L$-algebra and $0<=j<ell-1$, the coefficient formula is
$
 [X^j]P(X)=-sum_(a in L^times) a^(ell-1-j) P(a).
$
Indeed a nonconstant character of the cyclic group $L^times$ has zero sum, and the constant character sums to $ell-1=-1$ in $L$. The bound on the degree rules out aliasing of coefficients whose indices differ by $ell-1$.

#prop[Scalar inverse access][
Suppose any scalar coefficient of a given
$F in J_(H)[V] \/ (V^(H+1))$ can be read on demand and $F$ satisfies the hypotheses of the preceding inverse formula. Any coefficient in $S$ of the implicit solution can be computed by a fixed number of nested scans of length at most $ell$, using a constant number of field registers and loop counters in addition to the input coefficient routines. The same statement holds for any fixed composition of these operations, ordinary jet arithmetic, unit inversion, substitution of a nilpotent jet and products of at most $H+4$ supplied factors.
]

#proof[
For a single jet, addition uses individual coefficients and multiplication uses a convolution up to the requested degree. For a product of $u<=H+4$ factors, take the unique representatives of degree at most $H$ and multiply before truncating. Their product has degree at most $u H$. The coefficient formula reads only the current field label, a running product, a current factor evaluated by a sum through degree $H$, and a running sum. A unit inverse is its inverse constant times a geometric series through $H$ in one minus the normalized jet. Each power uses the same product method. Substitution at a jet $z$ with $z^(H+1)=0$ uses the finite sum of coefficients times $z^j$. These arguments also apply to an outer $V$ variable with coefficients in $J_H$. Every inner operation then has the single-variable implementation just given. The number of layers is fixed.

For the implicit equation, write $a_j=[V^j]F$, taking zero for $j>H$. Obtain $i=a_1^(-1)$ by the unit procedure. With $G=1,V$, the polynomial $G Psi^j$ has $V$-degree at most $1+H^3$. Extract its $j$th coefficient by a label $alpha in L^times$ and the formula above, with values in $J_H$. To see that the nested calculation still uses a bounded number of scans, lift the $a_j$ and $i$ to their degree-$H$ representatives in $S$. At this fixed $alpha$ compute the untruncated polynomials
$
 D(alpha)=sum_(j=0)^H a_(j+1)alpha^j, quad
 Psi(alpha)=i sum_(k=0)^H (1-i D(alpha))^k .
$
The $S$-degrees are at most $H$ and $H+2H^2$. Thus each lifted expression for $cal(S)(G)$, including the multiplier $(-a_0)^j$, has degree at most $M_0$. The whole solution expression
$
 cal(S)(V)sum_(k=0)^H (1-cal(S)(1))^k
$
has degree at most $(H+1)M_0$. Use a second label $beta in L^times$ to extract the desired coefficient in $S$. At this label each $a_(j)(beta)$ and $i(beta)$ is produced by one scalar sum and no list of powers need be retained. All the untruncated expressions reduce to the prescribed jets because reduction modulo $S^(H+1)$ respects addition and multiplication.

Only finite sums, products, coefficient calls, and powers with exponents at most $ell$ occur in these procedures. Each can be generated in index order with its own position and accumulator. A fixed number of such operations gives $ell^(O(1))$ arithmetic work and $O(1)$ live field elements and $O(log ell)$-bit counters beyond the input procedures. Composing a fixed number of coefficient readers multiplies polynomial costs and adds their storage bounds. No iteration indexed by $H$ calls its predecessor recursively.
]


== Initial arguments and ordinary polynomial paths <geo-nodes>

Continue with $H>=1$ and assume further that $ell>3$ and
$
 ell-1>8 dot 2^m.
$
Take a generator $gamma$ of $L^times$. For instance, to find one deterministically one can test each candidate, checking for each nonzero residue that some exponent from $0$ to $ell-2$ gives that residue. A successful candidate exists by cyclicity. The test uses at most $O(ell^4)$ field operations even by recomputing powers by successive multiplication, and a constant number of $O(log ell)$-bit registers. The candidate may be restricted to nonzero residues. The anchors throughout are $A=gamma$ and $B=gamma^2$. Their unit conditions follow from $gamma^j!=1$ for $j=2,4,6,-2$, since
$
 T(U)=(U-U^(-1))D(U^2).
$
This works first with an indeterminate nilpotent nome and then under every substitution of such a nome. All anchor data and the interpolation coefficients commute with those substitutions, since each unit inverse specializes to the inverse of its image.

Number the axes without repetitions by $0<=r_i<m$, and set $u_i=gamma^(2^(r_i))$. Then $u_i^4 != 1$. For every small vector $v$,
$
 0<abs(sum_i 2^(r_i) v_i)<2^m .
$
In fact the largest occupied power is greater than the sum of all smaller powers, and all powers sum to $2^m-1$. This remains true after changing an arbitrary subset of signs. It follows that $(product_i u_i^(v_i))^2!=1$. This argument needs no uniqueness assertion about the signed representations of nonzero integers. Coincidences of some $u_i$ with an anchor are permitted. No gap between an axis and an anchor is inverted.

Let the endpoint tuple consist of arbitrary coefficients $overline(a)_j$ of a long model and arbitrary $overline(X)_i,overline(Y)_i,overline(c)_i,overline(c)_(i j)$ in $L$ with $overline(c)_(i j)=overline(c)_(j i)$. Write
$
 P(a,b,c)=a+b S+(c-a-b)S^2, quad i_0=1/12.
$
Use the following ordinary polynomials in $L[S]$,
$
 a_(j)(S)&=overline(a)_j S^2 quad (j=1,2,3), \
 a_4 (S)&=P(-3i_0^2,-5,overline(a)_4), quad
 a_6 (S)=P(2i_0^3,-7i_0,overline(a)_6), \
 X_(i)(S)&=x_i^0+S(overline(X)_i-x_i^0), quad x_i^0=i_0+frac(1,b(u_i)), \
 Y_(i)(S)&=overline(Y)_i, \
 c_(i)(S)&=1+S(overline(c)_i-1), quad c_(i j)(S)=1+S(overline(c)_(i j)-1).
$
Their degrees are at most two and their values at $S=1$ are the prescribed inputs. From now on use their residues in $J_H$. All weight paths are units, regardless of their endpoints. For distinct axes $i,j$ the identity
$
 b(u_i)-b(u_j)=d(u_i u_j)d(u_i/u_j)
$
and the signed bound show $X_i-X_j$ is a unit. In particular matching endpoint abscissas cause no difficulty. The constant path $Y_i$ is used in an interpolation functional. The curve equation is instead imposed on the two ordinates constructed below.

== Matching the cubic <geo-match>

Let $cal(A)_t,cal(B)_t,lambda_t$ denote the target profiles and first cubic coefficient formed from $a_(j)(S)$. At the origin $lambda_(t)(0)=0$ and reduction modulo $S^2$ gives
$
 cal(A)_t=1+240S, quad cal(B)_t=1-504S.
$
Indeed the three low-index coefficients vanish to order two, so $cal(A)_t=-48a_4$ and $cal(B)_t=864a_6$ at that precision. Form the source chart with nome $V$ in the double jet $J_(H)[V] \/ (V^(H+1))$ and denote its profiles by $cal(A)_(s)(V),cal(B)_(s)(V)$. Solve the single equation
$
 F(V)=cal(A)_(s)(V)^3 cal(B)_t^2-cal(B)_(s)(V)^2 cal(A)_t^3=0.
$
At $S=0,V=0$ the constant vanishes. The first jet computation gives
$
 F(V) equiv 1728(V-S) quad mod (S,V)^2
$
because $3 dot 240+2 dot 504=1728$. This is nonzero in $L$ for every allowed prime. The constant coefficient of $F$ as a polynomial in $V$ belongs to $(S)$, and its linear coefficient is a unit. The nilpotent implicit solution yields a nome $tau$ with $tau equiv S$ modulo $S^2$. Write $tau=S V_0$, where $V_0$ is the polynomial obtained by shifting the degree-$H$ representative down one place and assigning zero to the unused top coefficient. This unit has constant one.

Evaluate the source chart at that nome. Its two profiles and both target profiles are units of constant one. Put
$
 s=(cal(B)_t cal(A)_s)/(cal(A)_t cal(B)_s), quad r=s^(-1), quad
 z=(lambda_t-s lambda_s)/12.
$
Then $s(0)=1$ and
$
 cal(A)_t=s^2 cal(A)_s, quad cal(B)_t=s^3 cal(B)_s .
$
The first follows by clearing the units and substituting the equation for the nome. Substitution of the first equality into the defining ratio gives the second. The two profiles and $lambda$ therefore match after $x'=s x+z$, and compatibility $4rho=mu^2-lambda nu$ gives the fourth coefficient as well. Solve $(1+V)^2-s^3=0$ by the same finite inverse at $V=0$. Its constant vanishes modulo $S$ and the linear coefficient is $2$. With $k=1+V$ at that solution we have $k(0)=1$, $k^2=s^3$. These operations require no nonzero discriminant at either end of the path.

== Lifting the coordinates and both signs <geo-signs>

For each $i$, solve the equation in $J_(H)[V] \/ (V^(H+1))$
$
 F_(i)(V)=h(u_i+V)+(z-X_i)r e(u_i+V)=0.
$
Here $h,e$ refer to the anchored chart at the solved nome. The input $u_i+V$ is a unit. At $S=0$ the nome vanishes, $s=r=1$ and $z=-frac(lambda_(s)(0),12)$. Hence the first-jet calculation at nome zero yields
$
 F_(i)(V) equiv 1-frac(b(u_i+V),b(u_i)) quad mod S.
$
Indeed translating to the short abscissa leaves $1/12+frac(1,b(u_i+V))$ and the first coordinate is $b(u_i+V)$. Consequently $F_i (0) in (S)$, and the coefficient of $V$ reduces modulo $S$ to
$
 -frac(2(u_i-u_i^(-1))(1+u_i^(-2)),b(u_i)),
$
a unit because $u_i^4!=1$. The inverse lemma gives a solution with constant zero, and adding $u_i$ gives a unit $U_i^+$ with constant $u_i$. Take $U_i^-=(U_i^+)^(-1)$. As $e,h$ are invariant under inversion, both arguments give the prescribed abscissa $X_i$ after the coordinate change.

Define the two generalized and ordinary ordinates by
$
 Z_i^±=-k frac(T((U_i^±)^2),e(U_i^±)^2), quad
 y_i^±=(Z_i^±-a_1 X_i-a_3)/2.
$
The denominators are units by $u_i^2!=1$, and $Z_i^+$ is a unit since $u_i^4!=1$. Oddness of $T$ gives $Z_i^-=-Z_i^+$. Subtracting the cubic right side from the square of the generalized ordinate gives four times the difference of the two sides of the long Weierstrass equation. As $4$ is invertible, both pairs $(X_i,y_i^±)$ lie on that model. Moreover $y_i^+-y_i^-=Z_i^+$ is a unit. Thus the weights
$
 omega_i^+=(overline(Y)_i-y_i^-)/Z_i^+, quad
 omega_i^-=(y_i^+-overline(Y)_i)/Z_i^+
$
sum to one and send the two values of the ordinate to $overline(Y)_i$ by weighted summation. For a polynomial of degree at most one in each ordinate, summing over all branch choices with product weights therefore gives its value at the unsplit ordinates. This follows one variable at a time by linearity, also when a weight happens to be zero. For a general polynomial one must first reduce the powers of each ordinate using its monic curve equation. Both branches satisfy that equation, so reduction preserves every branch value. The resulting procedure evaluates the reduced polynomial at the unsplit ordinates.

== Matching all signed seeds <geo-align>

Fix a branch $sigma in lr({+,-})^I$ and abbreviate its arguments and ordinates by $U_i,y_i$, with generalized ordinates $Z_i$. Define
$
 U_v=product_i U_i^(v_i).
$
For every small $v$ we have $U_v^2!=1$ modulo $S$ by the signed bound for the starting arguments. Hence $T(U_v)$, and thus $e(U_v)$, are units. Likewise $D_0 (U_a,U_b)$ is a unit whenever $a+b,a-b$ are both small.

The chart gives the desired abscissas but has its own homogeneous normalization. To adjust it, put
$
 p_i=c_i/(r e(U_i)), quad p_(i j)=c_(i j)/(r e(U_i U_j)) quad (i!=j).
$
These are units and $p_(i j)=p_(j i)$. In the quadratic scale of @geo-change take
$
 L_(i j)=cases(
 p_i & "if" i=j,
 p_(i j)/(p_i p_j) & "if" r_i<r_j,
 1 & "if" r_i>r_j.)
$
Then $L(b_i)=p_i$ and $L(b_i+b_j)=p_(i j)$ for distinct indices, with the correction factor occurring exactly once. The resulting family is
$
 k_v &= L(v) lr((r e(U_v),h(U_v)+z r e(U_v))), \
 delta(u,v) &= L(u)L(v)r D_0 (U_u,U_v).
$
It satisfies the pair and triple laws for the cubic of the chosen path. Its first coordinate at each singleton and positive pair has the required value, and its singleton second coordinates equal $c_i X_i$.

To verify the remaining seed coordinates, let $i!=j$ and denote the changed abscissa at $U_i U_j$ by $d$. The transformed secant equation gives
$
 (4(X_i+X_j+d)-lambda_t)(X_j-X_i)^2=(Z_j-Z_i)^2.
$
Here $Z_j-Z_i=2(y_j-y_i)+a_1 (X_j-X_i)$ and $lambda_t=-a_1^2-4a_2$. Cancel the $a_1^2$ terms and divide by $4(X_j-X_i)^2$, a unit. This gives
$
 d=frac(A_("sec")(X_i,y_i,X_j,y_j),(X_i-X_j)^2).
$
Thus the entire positive-pair seed agrees. Every other first coordinate or determinant inverted in @geo-grid is a unit by the small-vector tests above. Induction through that construction proves that its ordinary rational formulas on each branch give exactly the displayed $k_v$, with no unit hypothesis on the result of a large-index calculation.

*Comparison with the theta formula for nets.* The shape of this expression has a close precedent. Akbary, Kumar and Yazdani #prior("AKY", loc: "(2.4)") express real elliptic nets by a theta value at a product argument and factors with quadratic exponents. To identify those factors in the present normalization, write $i<j$ for axis order and put
$
 beta_i=v_i^2-sum_(j!=i) v_i v_j, quad
 eta=sum_i v_i^2 - sum_(i<j) v_i v_j .
$
Define
$
 cal(T)(v)=frac(T(U_v),
  product_i T(U_i)^(beta_i) product_(i<j) T(U_i U_j)^(v_i v_j)).
$
Each denominator is a unit. Substitution of the $p_i,p_(i j)$ into $L(v)$ gives the first coordinate of $k_v$ as
$
 e_v=r^(1-eta) lr((product_i c_i^(beta_i))) lr((product_(i<j) c_(i j)^(v_i v_j))) cal(T)(v)^2.
$
Indeed the total exponent of the $p$ factors is $eta$. On writing $t_i=U_i^2$ and $t_v=U_v^2$ the quotient becomes
$
 cal(T)(v)=(-1)^(1-eta) frac(
  lr((product_i t_i^(t(v_i)))) Theta(t_v),
  product_i Theta(t_i)^(beta_i) product_(i<j) Theta(t_i t_j)^(v_i v_j)).
$
Here $t(v_i)=frac(v_i (v_i-1),2)$. The power of $U_i$ before squaring its argument is $beta_i+sum_(j!=i)v_i v_j-v_i=v_i^2-v_i$. In the notation of the cited formula, its analytic factor $(2 pi "i"/alpha)^(eta-1)$ is replaced here by $(-1)^(1-eta)$, and the products are finite because the nome is nilpotent. We need the identity over a ring with nilpotents, variable singleton and pair scales, and a possibly nonunit theta value in the numerator. The proof above supplies it without analytic hypotheses. The two signs used in @geo-signs are the two roots of the ordinate equation. They play a different role from signs of real net values.

== Regular specialization and the three reads <geo-gates>

The rank-one quotient in this calculation also has a classical interpretation. In the normalized theta convention of #prior("StangeVal", loc: "(28)") the Tate-curve division function is
$
 Psi_M (u)=u^((M^2-M)/2) frac(Theta(u^M),Theta(u)^(M^2)).
$
When $Theta(Z^2)$ is a unit, direct substitution for odd $M$ gives
$
 T(Z)^(M^2-1) Psi_M (Z^2)=Z^(1-M) R_(M)(Z^2).
$
In fact the sign disappears and the exponent of $Z$ is $M^2-M-(M^2-1)$. We need the right side even at arguments where the division on the left is undefined. Its value there must be proved to agree with the polynomial ladder, since the ordinary multiplication identity alone does not determine it.

#theorem[Auxiliary gate identities][
On any branch of the path and for arbitrary lattice vectors $v,g$ and positive odd $M$,
$
 E_2 (v) &= L(v)^4 r T(U_v^2)^2, \
 B_(g)(v) &= L(v)^2 L(g)^2 r T(U_v^2) T(U_g^2), \
 cal(O)_(M)(v) &= L(v)^(2(M^2-1)) U_v^(2(1-M)) R_(M)(U_v^4).
$
The identities hold also when the relevant theta values are zero divisors.
]

#proof[
The first follows from $L(2v)=L(v)^4$. The second follows from the determinant formula and the parallelogram identity for $L$. For the third first omit the lattice scale, and regard the argument $Z$ as an indeterminate in the Laurent polynomial ring $J_(H)[Z,Z^(-1)]$. Keep the nome, anchors and curve parameters fixed. Write
$
 k'(Z)=(r e(Z),h(Z)+z r e(Z)).
$
The pair laws hold for all integral powers of $Z$. The element $T(Z)=-Z^(-1)(1-Z^2)D(Z^2)$ acts injectively by multiplication. Indeed $D(Z^2)$ is a unit and multiplication by $1-Z^2$ preserves a nonzero highest term up to sign and shift. This argument needs no integral domain. It follows that $r e(Z)$ also acts injectively.

Write $M=2j+1$. The odd ladder of @geo-odd therefore gives
$
 r T(Z)^2 J_(M)(k'(Z))
 &= delta(k'(Z^(j+1)),k'(Z^j)) \
 &= r T(Z^M) T(Z).
$
By the finite product definition,
$
 T(Z^M)=T(Z) Z^(1-M) R_(M)(Z^2).
$
Cancel the regular element $r T(Z)^2$ in the Laurent polynomial ring. The resulting identity for $J_M$ specializes by the ring homomorphism $Z mapsto U_v^2$, since $U_v$ is a unit. At this stage no theta value is cancelled. Finally the factor $L(2v)=L(v)^4$ on the two inputs of $J_M$ contributes the power $L(v)^(2(M^2-1))$ by homogeneity.
]

For clarity, each occurrence of $T(U_v^2)$ in these formulas contributes just
$
 -c sum_(a in J) epsilon(a) tau^(t(a)) U_v^(4a-2).
$
Each odd read uses exactly the four rectangles of @geo-rectangles with $u=U_v^4$, multiplied by its indicated prefactor. Thus one may use two one-dimensional theta indices for either of the first two reads, and a four-way choice and three indices for the last. If the components of $v,g$ are affine functions of digit variables and $M$ is fixed during the sum, the exponents of every $U_i$ and $L_(i j)$ after substitution are integer-valued quadratics in the combined indices. For example a central term in the odd read has exponent
$
 (2(1-M)+4(M(i-j)+k)) v_a
$
on the unit $U_a$. Its contribution to the exponent of $L_(a b)$ is $2(M^2-1)v_a v_b$. All factors $r,c$ are units. Each power $tau^l$ can be written as $S^l V_0^l$ with $l>=0$ quadratic and $V_0$ a unit. Thus the only required nonunit power has nonnegative exponent, including at the endpoints of every rectangle.


== Cost of a scalar coefficient <geo-price>

Here we give one explicit, deliberately loose arithmetic bound. It describes the path and chart alone, with the endpoint scalars, generator, current sign bits and axis indices supplied. In this intermediate accounting a read or negation costs one step and a binary addition, subtraction or multiplication costs two. A unary instruction for the $j$th power costs $j+1$ and one for field inversion costs $ell+1$. These are the charges in #raw("TateSchedule"). All such unary instructions here have cost at most $ell+1$. To see the same upper bound using field multiplications, a positive exponent at most $ell$ takes at most $2floor(log_2 ell)$ multiplications by binary powering from the high bit. Thus $4floor(log_2 ell)<=ell+1$ suffices, and holds for $ell>=11$ by checking $11<=ell<16$ and then each power of two. Exponent zero returns one. Use exponent $ell-2$ for inversion, with the inverse of zero defined to be zero. A sum or product costs one step for initialization and two per term besides its body. We account for indexing, generation of the supplied data and bit arithmetic separately. In particular neither a jet nor a product over choices is an input scalar.

#prop[Scalar access][
Any single coefficient of a branch input, of a weight $omega_i^±$, of $U_i$ or $L_(i j)$, or of $V_0,c,r$, takes at most
$
 (8(ell+2))^7800
$
steps and $31201$ live scalar or loop registers under these conventions. Evaluating the degree-$H$ representative of any one of them at one label costs at most $(8(ell+2))^7803$ steps and $31213$ registers.
]

#proof[
A scalar read has rank zero. A unary operation, binary operation or loop of length at most $ell$ adds one to the largest input or body rank. With sequential evaluation a rank $n$ computation takes at most $(8(ell+2))^n$ steps and $4n+1$ registers. Indeed if the previous time bound is $B>=1$, the three cases cost at most $B+ell+1$, $2B+2$ and $1+ell(B+2)$. At most four extra registers hold a saved argument, index, limit and accumulator, reused before the next iteration. Polynomial evaluation by the sum of coefficient times label power adds three ranks. Coefficient extraction by the character sum adds four, allowing for the final negation.

Use a bound for each possible coefficient of the input jets. The following entries are *additional* ranks, always measured from the largest bound for an input.
#block(breakable: false)[#align(center)[
#table(
  columns: (auto,auto,auto), inset: (x: 8pt, y: 3pt),
  align: (left,center,center), stroke: none,
  table.hline(stroke: 0.5pt),
  table.header([Operation], [One variable], [Two variables]),
  table.hline(stroke: 0.3pt),
  [Multiplication], [2], [3],
  [Evaluation in the last variable], [3], [4],
  [Coefficient from labels], [4], [5],
  [Product or power through $H+4$], [8], [17],
  [Geometric sum through $H$], [9], [18],
  [Unit inversion], [15], [41],
  table.hline(stroke: 0.5pt),
)
]]
The multiplication entry uses a product and one or two convolution indices. In the second column of costs, evaluating in the last variable and recovering its coefficient use a multiplication of single-variable jets and the outer sum. For a single-variable product combine $3+1+4$ for evaluation, multiplication over the factors and recovery. For two variables this gives $4+8+5$ using the product on the inner jets. A geometric sum adds one to each power bound. In inversion, first invert the constant at cost $1$ or $15$, normalize by multiplication, subtract from one, use the geometric sum and multiply by the inverted constant. This gives $1+2+1+9+2=15$ or at most $15+3+1+18+3<=41$.

For an implicit solve, first allow $15$ ranks for the single-variable inverse $i$ of the linear coefficient in $V$. Evaluation of all needed inputs at $beta$ adds three per path of dependence. From those scalar values the sums $D(alpha)$ and $Psi(alpha)$ of @geo-access cost at most three and eight additional ranks, respectively. The latter uses normalization, subtraction, a scalar power and sum, and a final multiplication. To obtain $cal(S)(G)$ add at most eight more for a power of $Psi(alpha)$, multiplication by $G(alpha)$, extraction at $alpha$, multiplication by $(-a_0)^j$ and summation. Combining the two such values by the geometric sum takes at most four further ranks. The final extraction at $beta$ costs four. This gives $15+3+8+8+4+4=42$ ranks.

We can consequently charge one level of $50$ scalar ranks for each jet operation, including a bounded product or power, inversion, or an entire implicit solve. Lifting to a constant in a second variable or shifting the nome coefficients requires only a change of coefficient index. The next table gives cumulative level bounds for the calculations above.
#block(breakable: false)[#align(center)[
#table(
  columns: (auto, auto), inset: (x: 8pt, y: 3pt),
  align: (left,center), stroke: none,
  table.hline(stroke: 0.5pt),
  table.header([Quantity], [Levels]),
  table.hline(stroke: 0.3pt),
  [Input coefficient paths, $X_i$, target $(lambda,mu,nu)$], [$7,9,10$],
  [Universal anchors with inverses, source $(lambda,mu,nu)$], [$14,57$],
  [Nome equation, $tau$ and $V_0$], [$64,65$],
  [Specialized anchors with inverses, source $(lambda,mu,nu)$], [$78,121$],
  [$s,r,z,k$], [$128,129,131,132$],
  [Point equation, $U_i^+$, either $U_i$], [$135,137,138$],
  [$Z_i^±, y_i^±, omega_i^±$], [$151,154,156$],
  [$p_i,p_(i j),L_(i j)$], [$151,152,154$],
  table.hline(stroke: 0.5pt),
)
]]

Here are details for reproducing the counts. Input powers of the generator require one level since $2^(r_i)<ell$. The initial abscissa takes six levels including that power, and the linear interpolation adds three. Directly forming the quadratic coefficient paths takes at most seven levels including $1/12$ and its powers. The formulas for the three target coefficients add at most three.

Relative to the maximum of the argument and nome levels, $P_H$ takes four levels for a power, a multiplication, a subtraction and a product. Hence $E_H^(-1)$ takes five and $c$ takes six. Use $T(U)=(U-U^(-1))D(U^2)$, with the two products in $D$ formed independently. The bounds for $T,e,D_0$ are $9,10,12$ respectively. This gives the required anchor data including inverse values in $13$ levels. Relative to the level of the prepared anchor data, $h$ takes $13$, and the trilinear remainder in @geo-cubic takes at most $22$. Indeed its first term $H_0$ costs at most $15$, and the homogeneous polynomial subtracted from it uses coordinate values through level $13$, squares, products and sums through level $21$.

For the interpolation, write $u=h e$, $v=e^2$ at the two anchors. Here $u(A)=0$, and $v(A)^(-1)$ and $u(B)^(-1)=frac(e(A),D_0 (A,B)e(B))$ are available within $12$ more levels. Take the successive remainders at $A A A,A A B,A B B,B B B$. Subtract the contributions of the previously determined coefficients and multiply by
$
 v(A)^(-3), quad v(A)^(-2)u(B)^(-1), quad
 v(A)^(-1)u(B)^(-2), quad u(B)^(-3),
$
respectively. These four calculations of $rho,nu,mu,lambda$ take at most $23,28,36,43$ levels relative to the anchor data. For instance the third subtracts $2nu v(A)u(B)v(B)$ and $rho v(A)v(B)^2$ before multiplying by the indicated pair of factors. Forming $cal(A),cal(B)$ adds at most two and four levels. Thus the universal nome equation costs at most $14+43+4+3=64$ levels. Recomputing the anchors with the solved nome costs at most $65+13=78$. The denominator of $s$ then costs at most $78+43+4+1=126$, its inverse $127$, and $s$ itself $128$. This gives the displayed costs of $r,z$ and the square-root solve including addition of one.

In the point equation the product $(z-X_i)r e(u_i+V)$ costs at most $134$ levels, so adding the other term gives $135$. Solving, adding $u_i$ and allowing inversion takes three more. Use the common value $e(U_i^+)$ for both ordinate denominators. Its inverse takes $148$ levels, and $T((U_i^±)^2)$ takes at most $148$. The generalized ordinate follows by squaring the inverse, multiplying by the theta value and including $-k$. The expression for $y_i^±$ adds at most three levels and the weight formula at most two more. For $p_i,p_(i j)$ start from levels $138,139$ for their arguments, add ten for $e$, and three for multiplication by $r$, inversion and multiplication by the prescribed weight. The triangular correction takes at most two more levels beyond $152$.

The largest count is $156$, so the total rank is at most $50 dot 156=7800$. This proves both bounds. At every loop the current body uses only the fixed formulas and current indices. A call for a coefficient above $H$ returns zero, including the top shifted coefficient for $V_0$. Even when all coefficients are visited in succession, only the current scalars are held.
]


== Evaluating the clearing product and scanning signs <geo-pool>

Write $cal(E)$ for the input tuple $(a_j,X_i,Y_i,c_i,c_(i j))$, with $Y_i$ the chosen ordinary ordinate on a branch. To specify a polynomial common to all the models, follow the fixed signed recipes of @geo-grid on the formal input variables. Use the given order on the axes to choose the first two occupied positions. For a pair with equal signs use the positive-pair seed in that order. For unlike signs put the positive singleton first and use differential addition with the positive pair as known difference. Negation of the whole lattice vector preserves the pair on a model. The numerator and denominator polynomials always use the prescribed order of the positive and negative axes. In particular $c_(i j)$ and $c_(j i)$ agree on a model without needing to be the same formal input variable.

Keep each scalar as an unreduced numerator and denominator. An input or literal $a$ begins as $(a,1)$. Negation changes the sign of the numerator, addition takes $(a,b),(c,d)$ to $(a d+c b,b d)$, multiplication takes them to $(a c,b d)$ and inversion exchanges the entries. In particular, differential addition uses the following operations in order,
$
 t=e_(u-v)^(-1), quad e_+=delta(u,v)^2 t, quad
 h_+=(M(k_u,k_v)-e_+ h_(u-v))t.
$
Use these expressions with the fraction rules just given, without prior cancellation or rearrangement, both here and when sampling. Equivalent rational expressions need not give the same unreduced numerator. Thus a signed vector $v$ has a four-entry output
$
 cal(F)(v)=(N_v,D_v,N'_v,D'_v),
 quad e_v=N_v/D_v, quad h_v=N'_v/D'_v
$
where the equalities of ratios are asserted on the models with unit denominators. The entries themselves are integral polynomials, independent of the model. For $v=0$ use $(0,1,1,1)$. Define the clearing product by
$
 P_("pool")(cal(E))=
 lr((product_(v "small") N_(v)(cal(E)))) lr((product_(i != j) (X_i-X_j)^2)).
$
The second product is over ordered pairs. The denominators $D_v,D'_v$ are units on the finite model with the signed hypothesis, and on every auxiliary branch before taking scalar labels. This follows by induction because an inverted unit with unit denominator has unit numerator. For each small $v$, also $e_v$ is a unit, proving the same for $N_v$. Hence $P_"pool"$ is a unit on these models. This suffices to handle even the inversions of determinants, since the pair law gives
$
 delta(a,b)^(-1)=delta(a,b)e_(a+b)^(-1)e_(a-b)^(-1)
$
in precisely the small cases needed. The product definition itself still uses the original exchange of entries for the determinant inverses.

At a scalar label the situation changes. Neither the sampled curve relations nor the unit assertions need hold. Evaluate all four entries by the polynomial rules above, including the exchange of entries. In particular there is no field division for any recipe step here, even if both entries become zero. By induction on formulas, this gives the evaluation of each specified numerator and denominator.

#lemma[Two rows suffice][
At one scalar label, with accesses to the sampled input tuple counted individually, the complete clearing product takes $O(3^(m)(m+1)^2)$ scalar operations and accesses, and $O(m+1)$ live scalar registers besides the input routine.
]

#proof[
Use the ordinals $0,...,m-1$ in axis order. For a single ternary vector $v$ write
$
 S_j=sum_(a>=j) v_a b_a, quad
 R_(j)(i)=cases(
 cal(F)(S_j+v_i b_i) & "if" i<j,
 cal(F)(S_j) & "if" j<=i<=m.)
$
Here $i=m$ is an extra column. The last row $R_m$ consists of singletons and zeros. To go from $R_(j+1)$ to $R_j$, copy $R_(j+1)(j)$ into each column $i>=j$. For $i<j$ with $v_j=0$ copy $R_(j+1)(i)$, and if $v_i=0$ copy $R_(j+1)(j)$. If both vanish, the two choices agree.

In the remaining case put $a=S_(j+1), b=v_i b_i,c=v_j b_j$. For $a=0$ take the signed pair in the prescribed order. Otherwise the first two occupied positions are exactly $i,j$. The seven inputs of the signed recipe are
$
 R_(j+1)(m), cal(F)(b), cal(F)(c), R_(j+1)(i), R_(j+1)(j),
 cal(F)(b+c), cal(F)(b-c).
$
The four short cases use at most the two indicated axes. Thus each cell takes a bounded number of operations and accesses. A Boolean flag updated on passing each position detects whether the remaining suffix vanishes. Induction proves that $R_0 (m)=cal(F)(v)$, with precisely the unreduced formulas required. The extra column alone suffices if $m=0$.

Enumerate $3^m$ masks by base-three digits minus one. Multiply their first entries into a running product, replacing the all-zero mask by the factor one. Then enumerate $m^2$ ordered pairs including the diagonal with factor one. Two rows of $m+1$ cells, a product register and the current indices suffice. This gives the asserted bounds. A sequential implementation of indexed access may incur additional polynomial factors in $m$ and in the bit lengths. The bound here concerns the scalar recurrence.
]

Here are the resulting outer scan counts for reconstructing the cleared weighted sum. For one choice of auxiliary prime and lifted endpoint, let $B_sigma$ be the jet of the unscaled box sum on a branch. Write $tilde(x)$ for the unique representative of degree at most $H$ of a jet $x$, and apply this notation componentwise. Given a nonnegative clearing exponent $A_0$, the polynomial evaluated at scalar labels on this branch is
$
 lr((product_i tilde(omega_i^(sigma_i)))) P_("pool")(tilde(cal(E)_sigma))^(A_0) tilde(B_sigma).
$
Assume its degree is below $ell-1$, as ensured by the separate clearing bound. Extract its coefficients of degrees $0$ through $H$ by the character sum of @geo-access. Reduction of this product modulo $S^(H+1)$ gives the product of the original jets. In this computation *all* coefficients are extracted after multiplication. Simply substituting $S=1$ in individual jets would discard the distinction between their higher and lower powers.

A direct repeated scan uses $(H+1)2^(m)(ell-1)$ sample calls, indexed by coefficient, sign vector and nonzero label. The sign at ordinal $i$ is positive when the $i$th bit of the branch number is one. There are $m$ weight evaluations, one clearing product, one powering and at most $H+1$ calls for a coefficient of $B_sigma$ per sample. The powering can use $O(1+log(1+A_0))$ multiplications by binary powering. The other scalar inputs at a label can each be supplied at the representative cost in @geo-price. Consequently the arithmetic besides the box calls and access to the supplied endpoint is bounded by
$
 O lr(((H+1)2^m ell lr((3^m (m+1)^2 (8(ell+2))^7803
  +H+log(1+A_0))))) .
$
The storage beyond the box and input routines is $O(m+1)$ scalar registers and $O((m+1)log ell + log(1+A_0))$ bits for control and indices. In particular $3^m<=4^m<ell^2$ by the starting-argument requirement. Both mask and sign scans can be generated by integer division and remainder on the current index. All coefficient loops reuse their bodies. These bounds do not require a table indexed by the masks, paths, signs or labels.

*Lean correspondence.* The literature comparisons in @geo-net, @geo-align and @geo-gates are explanatory. The formal proofs do not depend on them. The finite support implication with signed hypotheses and normalized rank-two lookup is in #raw("TateMarker"), theorem #raw("Curve.test_support"). The four rectangles are #raw("Trunc.regular_boxes") in #raw("TateBoxes"). The path construction in #raw("TateLift") yields #raw("Path.Stage.alignment"), and #raw("TateAux") proves the doubled, product and quotient identities for arbitrary valid recipes. The scalar schedule is bounded by #raw("Schedule.Branch.bounds") in #raw("TateAccess"). The uniform compilation uses separate proofs for individual indices, the two-row recurrence, arithmetic on the auxiliary residues and composition of the scans. In #raw("TateRAMBoxes"), #raw("Uniform.boxPlan") assumes a uniform procedure for numerical tables. The theorem #raw("Uniform.exactBoxes") separately assumes the required numerical accuracy. The derivation of those two premises belongs to the numerical and machine analyses.
