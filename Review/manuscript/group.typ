#import "common.typ": *
#let bits = math.op("bits")
#let ord = math.op("ord")
#let wt = math.op("wt")
#let jet = math.op("jet")
#let val = math.op("val")

= Arithmetic and a common annihilator <grp-field>

The group calculation has two requirements that affect the rest of the algorithm.
First, an integer killing the rational points suffices even when the input base has much smaller order. Second, to find a logarithm it suffices to evaluate sums that distinguish a single solution from the empty set. There is no need to control cancellation between two solutions. We give the preliminary calculation of the integer, then reduce the group problem to the promised evaluations on digit boxes.

== Input, output and size conventions <grp-input>

Let $p$ be prime, $e>=1$, $q=p^e$, and let $K$ be given in a polynomial basis
$
 K=FF_p [Z] \/ (Z^e - sum_(0<=j<e) c_j Z^j)
$
with irreducible defining polynomial. The $c_j$ and all other prime-field coordinates are given as integers in $[0,p)$. This convention allows a variable extension degree. Every finite field admits such a presentation. Indeed a generator of the cyclic multiplicative group generates the field over the prime field, so its minimal polynomial has degree $e$. An isomorphism carrying the coefficients and points to this presentation carries the chord and tangent law to the same law over $K$. Thus group orders, the least scalar and absence of a scalar are preserved and reflected. The input already uses this presentation. We make no complexity claim for finding an isomorphism from a different field representation.

The curve $E$ and its points $P,Q in E(K)$ are given on a smooth long Weierstrass equation
$
 y^2 + L(x)y = C(x), quad
 L(x)=a_1 x+a_3, quad C(x)=x^3+a_2 x^2+a_4 x+a_6 .
$ <grp-curve>
We use the usual group law with origin $O$ at infinity #prior("Silverman", loc: "III.1–2"). Write $[k]P$ for multiplication by an integer. The answer is the order $r=ord(P)$ together with the unique $k$ in $[0,r)$ satisfying $[k]P=Q$, or an indication that $Q$ is outside $⟨P⟩$. The order of $O$ is one. Smoothness, valid field data and valid points are promises. No order, factorization, choice of generator or promise of membership is supplied.

For $u>=1$ put $bits(u)=floor(log_2 u)+1$, and put $bits(0)=1$. Our size parameter is $b_0=bits(q)$. In schedules use
$
 b=b_0+1, quad a=bits(b), quad w=floor(sqrt(b a))+1, quad d=floor(b/w)+1 .
$ <grp-sizes>
The extra bit gives $2(q+1)<=2^b$. We will repeatedly use
$
 b<w d, quad b a<w^2<=4 b a, quad
 a<=w, quad (d-1)a<w, quad d a<=2w .
$
Indeed $a<=b$ since $b<2^b$, and $sqrt(b a)>=1$. The fourth inequality follows by multiplying $d-1<=b/w$ by $a$. In particular a fixed power of $b+1$ raised to $d$ is $2^(O(w))$, since $b+1<=2^a$. The same rate applies as a function of the original bit length. For $u>=2$, $bits(u)<=4 ln u$ by $ln 2>=1/2$, so $floor(sqrt(u bits(u)))+1<=4sqrt(u ln u)$. Increasing $u$ to $u+1$ at most doubles this integer width, since each factor under the square root at most doubles. All real logarithms in these bounds are natural unless a base is indicated.

*The binary record.* Write tuples as right-associated pairs, and write a vector as the list of its entries in increasing order of index, terminated by the integer zero. Thus a vector of length $e$ uses $e$ pair nodes. A field element is the vector of its $e$ coefficients. The input is the tuple of four records
$
 (p,e,(c_j)_(j<e)), quad
 (a_1,a_2,a_3,a_4,a_6), quad
 "point"(P), quad "point"(Q).
$
A point is a tuple $(1,x,y)$ if affine and $(0,0_K,0_K)$ at the origin. The output is the pair $(r,k+1)$ on a member and $(r,0)$ on a nonmember. A pair has a leading one followed by its two codes. An integer has a leading zero, then a one and the digit for each significant binary digit from low to high, then a zero. The integer zero has no significant digits. Recursive parsing consumes precisely one record and determines its tree uniquely. In particular, the compact bit string determines all mathematical input data.

For precision concerning input length, give an integer $u$ tree size $bits(u)+1$ and a pair size one plus the two sizes. Wire length is between the tree size and twice the tree size by induction. A coefficient vector has size at most $e(bits(p)+2)+2<=4 b_0$, using $e<=floor(log_2 q)$ and $e floor(log_2 p)<=floor(log_2 q)$. The first record has size at most $6b_0+4$, the curve at most $20b_0+4$, and each point at most $8b_0+4$. Including the three pairing bits, the compact length $l$ satisfies
$
 b_0 <= l^2, quad l<=128 b_0 .
$
For the lower comparison, $e$ and $bits(p)$ are both at most $l$ and $b_0<=e bits(p)$. A second encoding pairs $q$ with the compact input. It gives $b_0<=l<=128 b_0$ for the resulting length, even for very sparse field coefficients. This optional header is discarded and $q$ can always be recomputed from $p,e$.

*Elementary costs.* In the polynomial basis, multiplying by $Z$ shifts the coefficient vector and adds its last entry times $(c_j)$. Horner multiplication therefore uses $O(e^2)$ prime-field operations. This calculation works over any commutative ring in place of the prime field when reducing by a monic relation. In the field $K$, invert a nonzero element by binary powering to $q-2$, with value zero stipulated for the totalized inverse at zero. The separate zero branch includes $q=2$. All integers in prime-field operations have $O(b)$ bits with ordinary modular reduction, and binary powering uses $O(b)$ multiplications. Integer multiplication, division, comparison and extended Euclid have polynomial bit cost by schoolbook algorithms. The Euclidean remainder falls by a factor of at least two every two steps, and the coefficient recurrences have polynomial bit length even under the crude bound obtained by multiplying by one plus the largest input at each step.

Point addition tests for the origin first. At distinct abscissas the line slope is the ratio of the ordinate and abscissa differences. At equal abscissas the points are equal or opposite. Opposites sum to $O$, including a self-opposite input. For the remaining doubling case the slope is $(C'(x)-a_1 y)/(2y+L(x))$. A line $y=m x+v$ through two inputs of abscissas $x,u$ gives the sum with abscissa $z=m^2+a_1 m-a_2-x-u$ and ordinate $-m z-v-L(z)$. All permitted divisions have nonzero denominator. These formulas apply unchanged in characteristics two and three. Thus adding, testing equality and binary multiplication by a scalar of polynomial bit size all use polynomial time and space, including the cost of sequential access to the coordinate vectors.


== The scalar to be reconstructed <grp-annihilator>

We use the torsion-prime method of Schoof #prior("Schoof") #prior("SchoofSurvey"). We include the proofs to identify what is required in arbitrary characteristic and to make explicit the steps that take place in a finite algebra. This preliminary calculation only needs the following conclusion.

#prop[Common annihilator][
There is a deterministic calculation using polynomial time and space in $b$ which returns an integer $N$ with $0<N<2(q+1)$ and $[N]R=O$ for every $R in E(K)$.
]

We first obtain a geometric identity that characterizes enough residues of the required scalar. The proof uses a height calculation on polynomial vectors. The same addition and subtraction map is available in Mathlib #prior("AddSubMap"). A related use of this map in Lean is the height argument of #prior("ManinHeight").

Work over the algebraic closure $overline(K)$ and put $G=E(overline(K))$. Call a property generic if it holds outside a finite subset of $G$. Every abscissa has one or two points above it, so $G$ is infinite. For polynomials $A,B$ in $x$ one has
$
 (A+B y)(A-B L-B y)=A^2-A B L-B^2 C .
$
If $A,B$ are both nonzero, the two pure terms on the right have degrees of opposite parity and the mixed term has degree strictly below their maximum. The right side is also nonzero if just one of $A,B$ is nonzero. Hence $A+B y$ vanishes at only finitely many points unless both coefficients are zero. The expressions $(A+B y)/R$ for $R!=0$ polynomial form a field up to generic equality. The displayed formula supplies inverses, and reduction of $y^2$ supplies products.

Consider the group endomorphisms $f$ of $G$ that are zero or generically affine with coordinates in this field. They are closed under addition and negation. Indeed every equality test in the addition law has a generic outcome by the preceding calculation. A homomorphism which vanishes generically vanishes everywhere, since every element is a difference of two elements outside any prescribed finite exceptional set. A nonzero $f$ in this class has finite kernel and thus finite fibres and infinite image. Consequently substitution into generic formulas by a nonzero argument preserves generic equality, and composition is also closed.

For $f!=0$, its abscissa is invariant under negation of the input. In a presentation $(A+B y)/R$ this gives $B(2y+L)=0$ generically. In characteristic two, $L$ cannot be the zero polynomial. Otherwise any root of $C'$ would give a singular point over the closure. In other characteristics $2y+L$ is generically nonzero by the norm calculation. Thus $B=0$ in every case.

Write $kappa(P)=(x(P):1)$, $kappa(O)=(1:0)$ in projective coordinates, here in numerator-first order. Choose a coprime polynomial pair $(U_f,V_f)$ giving $kappa(f P)$ generically as a function of $x(P)$, with $(1,0)$ for the zero map. Put $delta(f)=max(deg U_f,deg V_f)$, ignoring zero polynomials. The infinite image property gives $delta(f)>0$ for nonzero $f$, while $delta(0)=0$.

#lemma[Polynomial height][
For endomorphisms in this class,
$
 delta(f compose g)&=delta(f)delta(g), \
 delta(f+g)+delta(f-g)&=2delta(f)+2delta(g).
$
]

#proof[
A polynomial vector has height $h$ if it has no common finite zero over the algebraic closure and its maximal coordinate degree is $h$. Two such vectors giving the same generic projective value have the same height. Indeed their two-by-two minors vanish identically, so they differ by a rational scalar. Its reduced denominator divides each coordinate of the first vector and its numerator divides each coordinate of the second. Both must be constant. If homogeneous forms of degree $m$ have no common projective zero, applying them to a vector of height $h$ gives height $m h$. Evaluate at each finite argument to see that the new vector has no common zero, and at the vector of top coefficients to see that some degree reaches $m h$. The same argument for forms of bidegree $(s,t)$ gives height $s h_1+t h_2$ on two input vectors.

For composition, homogenize $(U_f,V_f)$ to degree $delta(f)$. The leading coefficients exclude a common zero at infinity. Apply this pair to the representative of $g$, using the finite fibres of $g$ when $g!=0$. The case of either map zero follows directly.

For addition and subtraction define the projective maps
$
 S((a:b),(c:d)) &= (a c : a d+b c : b d), \
 M_0 (s,t,u) &= s^2-b_4 s u-b_6 t u-b_8 u^2, \
 M_1 (s,t,u) &= 2t s+b_2 s u+b_4 t u+b_6 u^2, \
 M_2 (s,t,u) &= t^2-4s u ,
$
where $M=(M_0:M_1:M_2)$ and
$
 b_2 &=a_1^2+4a_2, quad b_4=a_1 a_3+2a_4, quad b_6=a_3^2+4a_6, \
 b_8 &=a_1^2 a_6+4a_2 a_6-a_1 a_3 a_4+a_2 a_3^2-a_4^2 .
$
We verify the projective identity
$
 M(S(kappa(P),kappa(Q)))=S(kappa(P+Q),kappa(P-Q))
$ <grp-add-sub>
and nonvanishing of the left vector on every pair of geometric points. For $P=(x,y)$, $Q=(v,z)$, $x!=v$, put
$
 lambda=(y-z)/(x-v), quad mu=(y+z+L(v))/(x-v), quad
 U(t)=t^2+a_1 t-a_2-x-v .
$
The two abscissas are $U(lambda),U(mu)$. Expanding and replacing $y^2$ by $C(x)-L(x)y$ and $z^2$ by $C(v)-L(v)z$ gives
$
 (x-v)^2 (U(lambda)+U(mu)) &=2(x+v)x v+b_2 x v+b_4 (x+v)+b_6, \
 (x-v)^2 U(lambda)U(mu) &=(x v)^2-b_4 x v-b_6 (x+v)-b_8 .
$
For the second identity one can multiply through by another $(x-v)^2$ before reducing the fourth powers. The third projective coordinate is $(x-v)^2$, so no division by two enters.

If $x=v$, then $Q=plus.minus P$, and the vector on the left is
$
 (x^4-b_4 x^2-2b_6 x-b_8, (2y+L(x))^2, 0).
$
In fact put $D_1=C'(x)-a_1 y$ and $S_1=2y+L(x)$. Substituting $y^2=C(x)-L(x)y$ gives
$
 D_1^2+a_1 D_1 S_1-(a_2+2x)S_1^2=x^4-b_4 x^2-2b_6 x-b_8.
$
When $S_1!=0$ the ratio of the first two coordinates is therefore the doubling abscissa. When $S_1=0$ the first coordinate is $D_1^2!=0$ by smoothness. Then both output points are $O$. If one input is $O$, direct substitution gives $(x^2,2x,1)$ for the other input of abscissa $x$, or $(1,0,0)$ for two origins.

The map $S$ forms the coefficients of a product of two nonzero linear forms. It never vanishes and is surjective over the algebraic closure by factorization of binary quadratics. Every projective abscissa lifts to a point. The verification on points therefore excludes any projective common zero of the three forms $M_i$. With $P=f R$ and $Q=g R$ the two sides have heights $2(delta(f)+delta(g))$ and $delta(f+g)+delta(f-g)$, respectively. This proves the second equality.
]

#lemma[Frobenius identity][
Let $F$ denote the $q$-power Frobenius on $G$ and $I$ the identity map. For $N=delta(F-I)$ one has $0<N<2(q+1)$ and
$
 F^2 R+[q]R+[N]F R=[q+1]F R quad (R in G).
$ <grp-frob>
]

#proof[
Put $B(f,g)=delta(f+g)-delta(f)-delta(g)$. This is symmetric, with $B(f,f)=2delta(f)$ by the parallelogram identity. That identity also gives
$
 B(-f,h) &=-B(f,h), \
 B(f+g,h)+B(f-g,h)&=2B(f,h).
$
Interchanging $f,g$ and adding the two versions of the second equation gives additivity. Thus $B$ is biadditive and $delta(j f)=j^2 delta(f)$ for integral $j$.

Frobenius is injective and respects the group operations since the coefficients are in $K$. The degrees of $I,F,X=F^2$ are $1,q,q^2$ by their abscissas. Write $t=B(F,I)$. By composition,
$
 delta(X-F)=q delta(F-I), quad
 delta(X-I)=delta(F+I)delta(F-I).
$
Expanding yields $B(X,F)=q t$ and $B(X,I)=t^2-2q$. Consequently
$
 delta(X-t F+q I)=q^2+t^2 q+q^2-t(q t)+q(t^2-2q)-q t^2=0.
$
Positive definiteness makes this endomorphism zero on every point. Since $N=q+1-t$, the asserted identity follows. Since $delta(F)=q!=1=delta(plus.minus I)$, both $F-I$ and $F+I$ are nonzero. Their positive degrees add up to $2(q+1)$.
]

On the $F$-fixed points the identity reduces to $[N]R=O$. The remaining task is to compute $N$. The argument needs neither an identification of $N$ with the group cardinality nor a bound on the Frobenius trace.


== Extracting a residue without splitting polynomials <grp-torsion>

Fix an odd prime $ell!=p$. We construct a finite algebra in which to test the Frobenius identity. Repeated factors of its defining polynomial are allowed. The elementary observation used here is that every nonzero point killed by $ell$ suffices for the same residue test. See also #prior("Sutherland", loc: "Lemma 8.2 and Algorithm 8.3") for the use of a proper factor in Schoof's algorithm.

#lemma[Polynomial pairs][
One can construct polynomials $H_j,E_j in K[T]$ for $j>=1$ representing the abscissa of $[j]R$ on every affine geometric point $R=(x,y)$ by
$
 kappa([j]R)=(H_j (x):E_j (x)).
$
The pair never vanishes simultaneously. Its degrees and top coefficients satisfy
$
 deg H_j &<= j^2, quad [T^(j^2)] H_j=1, \
 deg E_j &<= j^2-1, quad [T^(j^2-1)] E_j=j^2 " in " K .
$
Here the last coefficient may be zero.
]

#proof[
Start with $A_0=(1,0)$, $A_1=(T,1)$ and write $A_j=(H_j,E_j)$. Use the polynomial representatives of $S,M$ above. To obtain $A_(2j)$ from $A_j$, take the first two components of $M(S(A_j,A_j))$. To obtain $A_(2j+1)$, set $z=M(S(A_(j+1),A_j))$ and take
$
 A_(2j+1)=(z_1-T z_2,z_2).
$
For doubling, the difference point is $O$, so the first two coordinates of the output triple give the desired pair. For the odd index, the difference point is $R$. If the sum abscissa is represented by $(H,E)$, the output triple is proportional to $(x H,H+x E,E)$ with nonzero proportionality factor. This proves correctness and simultaneous nonvanishing, including cases where one of the points is $O$. The rules at $j=0$ also reproduce the two initial pairs by substitution.

For even indices the only terms at the specified top degrees are $H_j^4$ and $4 H_j^3 E_j$. For an odd index $n=2j+1$ with $j>=1$, write $u=(j+1)^2$, $v=j^2$, $s=u+v$, so $n^2=2s-1$. The last coordinate is $(H_(j+1)E_j-E_(j+1)H_j)^2$, of degree at most $2s-2$ with coefficient $(v-u)^2=n^2$ there. In the middle coordinate the term $2 t s'$ of $M_1 (s',t,u')$ gives coefficient $2s$ at degree $2s-1$, and every other term has smaller degree. Subtracting $T z_2$ leaves coefficient $2s-n^2=1$. This proves the assertions by induction.
]

In particular $E_ell$ has degree $ell^2-1$ with leading coefficient $ell^2!=0$. Consider the algebra
$
 cal(A)=K[T,Y] \/ (E_ell (T),Y^2+L(T)Y-C(T)).
$
Normalizing the first relation by $ell^(-2)$ makes it monic. Successive division by the two monic relations gives a basis $T^i,T^i Y$ for $0<=i<ell^2-1$. Thus $cal(A)$ is nonzero and has dimension $r=2(ell^2-1)$. Every $K$-algebra map from $cal(A)$ to $overline(K)$ sends $(T,Y)$ to an affine point $R$ with $[ell]R=O$. Hence $F R$ has exact order $ell$. Subtracting the Frobenius identity shows that in every such specialization,
$
 F^2 R+[q]R+[j]F R=[q+1]F R quad <==> quad j equiv N mod ell .
$ <grp-trial>

#lemma[Consistent choices of field operations][
For each $0<=j<ell$ the equality on the left can be tested deterministically in polynomial time and space in $b+ell$, with the same result as in every specialization.
]

#proof[
Run the point and field formulas on representatives in $cal(A)$. Keep a list of generators of a proper ideal $J$, initially the zero ideal. To test a coefficient $h$ for zero, try to solve $h u equiv 1 mod J$. If the solve succeeds, take the nonzero branch and use $u$ for an inverse when needed. Otherwise adjoin $h$ to the generators of $J$ and take the zero branch. The enlarged ideal remains proper since $1 in J+h cal(A)$ would give a solution. Earlier decisions remain valid in each later quotient. Field equality is a zero test of a difference. Use the stated origin and opposite-point branches before division, and compute Frobenius on coordinates by $q$-th powering.

Here are precise details of the linear solve. Write $v_i$ for the displayed basis. Maintain two-register columns with entries in $cal(A)$, initially
$
 (h v_i,-v_i), quad (g v_i,0) quad (g " a stored generator of " J),
$
and target $(1,0)$. For each of the $r$ field coordinates of the first register, take the first column nonzero in that coordinate as pivot. Subtract from the target and every column the scalar multiple of this pivot clearing that coordinate. If no pivot exists leave the registers unchanged. All earlier cleared coordinates of the columns stay zero. The first registers of all columns vanish at the end.

The invariant on a column $(x,u)$ is $x+h u in J$. On the target it is $x+h u equiv 1 mod J$. Thus if the target ends with zero first register it gives a valid inverse. Conversely, the first registers initially span $h cal(A)+J$. If the initial target's first register belongs to this span, the same holds after each sweep, since the same linear projection acts on every first register including the target. It must then finish at zero. This proves both outcomes of the solve.

At termination, the nonzero finite algebra $cal(A) slash J$ has a maximal ideal. Its residue field is a finite extension of $K$, which embeds over $K$ into $overline(K)$. Under the resulting specialization of the original algebra every zero branch, nonzero branch and inverse agrees with honest field operations. In particular the chosen origin flags and coordinate equality tests agree with evaluating the point formulas there. This is a form of dynamic evaluation #prior("Duval"). The tested equality has a common truth value in all specializations, so it suffices to retain one consistent possibility. No branching search tree or field factor has to be stored.

To bound the calculation, maintain the two pairs at indices $j,j+1$ as a binary prefix of the desired index is extended. The next adjacent pair uses the middle odd pair and one of the two doubles. Compute in $K[T] slash (T^(ell^2+1))$. Truncation commutes with the polynomial recursions and the final denominator is below the cutoff, so every required coefficient is recovered. This uses $O(log ell)$ updates on vectors of length $ell^2+1$. Construct the two successive monic algebras from those coefficients. Each multiplication there uses $O(r^2)$ field operations by the shift and Horner procedure.

Each binary point multiplication uses at most two additions per bit. Each addition and the final point comparison use a bounded number of zero tests. The total number of decisions in one trial is $m=O(b+log ell)$, including the scalar $j$. Each decision adds at most one ideal generator. There are at most $(m+1)r$ columns, each of two vectors of length $r$. Their construction costs $O((m+1)r^3)$ ground-field operations. The $r$ pivot searches and sweeps have the same upper bound, as each column visit costs $O(r)$. This accounts for one solve. All solves in the trial together take $O((m+1)^2 r^3)$ field operations. These polynomial bounds also allow sequential list scans, allocating a fresh list on each sweep and retaining earlier values if necessary. All coefficient operations have polynomial bit cost. The sizes throughout, including every intermediate vector and list of generators, are polynomial in $b+ell$.
]

== Recovering the integer <grp-crt>

#proof[
To finish the common annihilator proposition, set
$
 u=2b+6, quad m=8u^2, quad L_0=2m+1 .
$
Use all odd primes $ell<L_0$, recognized by trial division. For $ell!=p$, scan all $0<=j<ell$ in the preceding test. Exactly one succeeds. Multiply that $j$ by $p$ to obtain a residue of $z=p N$. For $ell=p$ use residue zero. Thus the same prime schedule works for all characteristics.

The product $M$ of the selected primes exceeds $8 dot 2^(2b)$. Indeed
$
 binom(2m,m)>=4^m/(2m+1)>2^m ,
$
since the central term is largest and $2m+1<2^m$ for $m>=4$. The contribution of any prime to this binomial coefficient is at most $2m$. For each power $v$ of the prime the valuation formula for factorials contributes $floor(2m/v)-2floor(m/v)$, which is zero or one and vanishes above $2m$. If there were at most $u$ primes up to $2m$, the coefficient would be at most $(2m)^u <= 2^((4+2u)u)<=2^m$, using $u<=2^u$. Hence at least $u$ odd primes remain after removing two. Their product is at least $2^u$.

We have $0<z<2^(2b)$, so ordinary Chinese remaindering and division by $p$ recover $N$. To specify also the version using repeated short modular products, take $L_0$ moduli $m_i$, equal to the index for a selected prime and otherwise one. Put $M_i=M/m_i$. Compute $s_i in [0,m_i)$ by multiplying the residue by the Bézout inverse of $M_i$ modulo $m_i$, using zero when $m_i=1$. In the proof write
$
 S=sum_i s_i M_i=z+k M, quad S/M=sum_i s_i/m_i .
$
The integer $k$ can be recovered without storing $S$. For $A=32(L_0+1)$ compute $U=sum_i floor(A s_i/m_i)$. Then $0<=S/M-U/A<1/32$ and $0<z/M<1/8$. Rounding $U/A$ to the nearest integer returns $k$. Accumulate $S-k M$ modulo $2^(2b)+1$, regenerating each cofactor by modular products that skip its own index. This gives $z$ exactly, as it lies in the canonical range. No coprimality with this final modulus is needed.

There are $O(L_0^2)$ residue trials before any repeated scans. Here $L_0=O(b^2)$. All loops, including cofactor regeneration and primality by division, have polynomial bounds. Every retained value has polynomially many bits. Exact division of the result by $p$ completes the deterministic polynomial-time and polynomial-space calculation.
]


= From group logarithms to digit boxes <grp-reduction>

We now have a positive annihilator $N<=2^b$. All group arguments through the prime-power reduction apply in any abelian group with $[N]P=[N]Q=O$. For simplicity write $P,Q$ also for the projections furnished to a local problem. Throughout, an order is always computed, even when a logarithm does not exist.

== Bounds for the trial division <grp-cutoff>

Use the parameters in the size conventions and set
$
 h=2d, quad C_0=100(b+2)^2, quad U_0=1+b h dot 4^h, quad T_0=C_0+2U_0 .
$ <grp-threshold>
There are $h$ radix powers in each list that will be used below. The number $U_0$ bounds the number of candidate radices and $T_0$ bounds the primes to be removed by trial division. These quantities satisfy
$
 U_0<=128 dot 2^(2w)+1, quad T_0<=2^(2w+10).
$
Indeed $a=bits(b)>=2$. For $d>=2$ we have $2(d-2)+a<=(d-1)a<w$, so integrality implies $4d+2a<=2w+6$. The same last bound for $d=1$ follows from $a<=w$. Since $w>=2$, $d<=b$. Hence $b h dot 4^h<=2^(2a+1+4d)<=2^(2w+7)$. Finally $b+2<=2 dot 2^w$, which gives the second estimate.

== Coprime components and digits <grp-primary>

#lemma[Projection and recombination][
For a splitting $N=u v$ with positive coprime $u,v$, solve for $([v]P,[v]Q)$ with annihilator $u$ and $([u]P,[u]Q)$ with annihilator $v$. The order of $P$ is the product of the two returned orders. A scalar exists precisely when both calls return scalars. The least nonnegative scalar then results from Chinese remaindering modulo the two *returned orders*.
]

#proof[
For any point $R$, simultaneous vanishing of $[u]R$ and $[v]R$ implies $R=O$ by the Bézout identity. Apply this to $[k]P$ and to $[k]P-Q$. The two projected orders $r_1,r_2$ divide $u,v$ respectively, so they are coprime. The scalars killing $P$ are exactly the common multiples of the two orders. For projected logarithms $k_1,k_2$, the full set of solutions is given by $k equiv k_i mod r_i$ for $i=1,2$. If $x r_1+y r_2=1$, reduce $k_1 y r_2+k_2 x r_1$ to $[0,r_1 r_2)$. This covers a modulus of one on either side. Failure in either projection precludes a full solution.
]

Remove first the full power of $p$ dividing $N$. Then repeatedly find a prime $ell<=T_0$ dividing the remaining integer, if any, and remove its full power. To find a divisor, test the integers up to $T_0$ for primality by trial division and for divisibility, choosing the largest successful one. This can be done by retaining a single running choice. Every nontrivial removal divides the remaining integer by at least two. At most $b$ such removals can occur. At each splitting use the projection lemma. At the end a positive integer $n$ remains, with
$
 n<=2^b, quad p ∤ n, quad ell>T_0 " for every prime " ell ∣ n .
$
In particular $n$ is odd. No factorization of $n$ is used. The case $n=1$ is permitted.

For a primary component with annihilator $ell^s$, find the first $j$ with $[ell^j]P=O$ by successive multiplications by $ell$. Then $ord(P)=ell^j$. If $[ell^j]Q!=O$, return this order and absence. Otherwise apply the usual digit reduction of Pohlig and Hellman #prior("PohligHellman"). For $j=0$ the scalar is zero. For $j>=1$ put
$
 U=[ell^(j-1)]P, quad V=[ell^(j-1)]Q .
$
The point $U$ has exact order $ell$ and $[ell]V=O$. A digit routine must return the unique $c in [0,ell)$ with $[c]U=V$, or report absence. On absence no solution of the original instance exists. Otherwise every solution is congruent to $c$ modulo $ell$. The new pair
$
 ([ell]P,Q-[c]P)
$
has base of order $ell^(j-1)$ and target killed by that same integer. If the new problem has least scalar $k'$, the old one has least scalar $c+ell k'$. Indeed substitution proves the equality, the scalar lies below $ell^j$, and conversely any solution would give one of the new problem by subtracting $c$ and dividing by $ell$. This establishes correct detection of absence at any depth, including targets in a different cyclic subgroup of the same exponent.

For $ell<=T_0$, enumeration of $0<=c<ell$ suffices. The trial divisions and enumerations thus take at most a polynomial in $b$ times a fixed power of $T_0$ in bit operations. All loop counters, primes, partial orders and products of orders have polynomial bit length. There are at most $b$ nontrivial projections and at most $b$ digits on any primary component. One may keep their records or recover a previous state by replaying its indexed prefix of the loop. For instance each of at most $b$ backward digit steps may replay at most $b$ forward steps. The fixed nesting of the projection and digit loops allows this polynomial overhead while retaining polynomial space. The large characteristic case $ell=p>T_0$ requires a different digit routine because $p$ itself can have size exponential in $b$.

== A digit in characteristic $p$ <grp-miller>

This part uses the established additive transfer on $p$-torsion #prior("Semaev"). The slope form of the calculation appears in #prior("Belding", loc: "Prop. 5.1"), with credit there to Rück and a reference to Kunihiro and Koyama. We give a direct coefficient proof of the required identity and nonvanishing. It keeps the computation in the input field, using the multiplication chain of a Miller function #prior("Miller").

Assume $p>T_0$, in particular $p>3$. Pass to a short model by putting
$
 s=-a_1/2, quad r=-(a_2-s a_1-s^2)/3, quad t=-(a_3+r a_1)/2,
$
and taking $X=x-r$, $Y=y-s X-t$. Indeed substituting $x=X+r$ and $y=Y+s X+t$ gives new first three coefficients $a_1+2s$, $a_2-s a_1+3r-s^2$, $a_3+r a_1+2t$, all zero. This invertible affine transformation extends to a projective linear transformation preserving the origin, lines and tangencies. It carries the group law and smoothness to the short curve
$
 Y^2=f(X)=X^3+A X+B .
$
The polynomial $f$ has no repeated root in the algebraic closure, since such a root with ordinate zero would be singular.

For points $R,S$ on the short model let $m(R,S)$ be their joining slope, with the tangent used at equality and value zero on a vertical line or if either input is $O$. Carry one extra field value during binary multiplication by $p$, with operation
$
 (R,u),(S,v) mapsto (R+S,u+v+m(R,S)).
$
Start at $(O,0)$ and use $(U,0)$ for a set bit, doubling the current pair before each bit addition. Denote the final field value by $alpha(U)$.

#lemma[The slope coefficient][
If $[p]U=O$ then $alpha([k]U)=k alpha(U)$ for $k>=0$. If in addition $U!=O$ then $alpha(U)!=0$.
]

#proof[
Work in the affine coordinate ring $cal(R)=K[X,Y] slash (Y^2-f(X))$. Every element has unique form $g+h Y$ for $g,h in K[X]$. Associate to it the polynomial
$
 sigma(g+h Y)=g(T^2)-T^3 h(T^2).
$
A nonzero element has nonzero polynomial by the opposite parity of its two terms. Let $nu$ be its degree in $T$ and $jet$ the ratio of the coefficient one below the leading term to that leading coefficient, with ratio zero for constants. In multiplying $g+h Y$ and $u+v Y$, the discrepancy between the polynomial of the product and the product of the polynomials is
$
 h(T^2)v(T^2)(A T^2+B).
$
If nonzero this has degree at least four below the sum of the two top degrees. Consequently $cal(R)$ is a domain, $nu$ is additive on products, and so is $jet$ by the formula for the second coefficient of a product. Units have degree zero and hence jet zero. A vertical line $X-x$ has degree two and jet zero. A line $Y-m X-c$ has degree three and jet $m$.

For an affine point $R=(x,y)$ put $I_R=(X-x,Y-y)$ and $wt(R)=1$. Put $I_O=cal(R)$ and $wt(O)=0$. We claim that for each addition $R+S$ there exist nonzero $a,c in cal(R)$ such that
$
 I_R I_S (c)&=I_(R+S)(a), \
 nu(a)+wt(R+S)&=nu(c)+wt(R)+wt(S), \
 jet(a)&=jet(c)+m(R,S).
$ <grp-line-ideal>
Here $(a)$ denotes the principal ideal. For an input $O$ take $a=c=1$. For affine opposites take $a$ the vertical through $R$ and $c=1$. Otherwise take $a$ the joining line and $c$ the vertical through $R+S$. The last two equalities follow from the degree and jet computations.

For the ideal equality, first observe $(X-x)=I_R I_(-R)$. If $y!=0$, the two ideals are comaximal and their intersection is $(X-x)$ by reduction modulo $X-x$, where $Y^2-y^2$ has distinct linear factors. If $y=0$, then $f=(X-x)g_0$ with $g_0 (x)!=0$. The ideal $I_R^2$ contains $(X-x)^2$ and $Y^2=(X-x)g_0$, so it contains $X-x$ by Bézout. Its generators all lie in $(X-x)$.

For the nonvertical joining line write $a=Y-l(X)$ and let $R_i=(x_i,l(x_i))$ be $R,S,-(R+S)$ with multiplicity. Then
$
 (Y-l(X))(Y+l(X))=f(X)-l(X)^2=product_(i=1)^3 (X-x_i).
$
The product of the three point ideals lies in $(a)$ since each ideal is generated by $X-x_i$ and $a$. For the reverse inclusion, at a point of multiplicity $u>=2$ the tangent is nonvertical, hence its ordinate is nonzero. Thus $Y+l(X)$ has nonzero value there and is a unit modulo the $u$-th power of the point ideal. Indeed its difference from that value lies in the ideal, so a finite geometric series gives the inverse in the quotient. The displayed equality puts $a$ in this ideal power. At simple points membership is immediate. Powers at distinct points are comaximal, so $a$ lies in the product. Multiplying the resulting line identity by $I_(R+S)$ and using the vertical identity proves the claim.


Run the same binary rule for any nonnegative multiplier. By induction on this chain, an entry $([j]U,z_j)$ has nonzero witnesses $a_j,c_j$ satisfying
$
 I_U^j (c_j)&=I_([j]U) (a_j), \
 nu(a_j)+wt([j]U)&=nu(c_j)+j wt(U), \
 jet(a_j)&=jet(c_j)+z_j .
$
Both initial entries have witnesses equal to one. For a join, multiply the two numerators and the joining numerator, and likewise the denominators. The three identities follow by multiplication of ideals and addition of degrees and jets.

If $[p]U=O$, then $(a_p)=I_U^p (c_p)$, so $a_p=c_p F_U$ with $F_U in cal(R)$. Cancelling the nonzero principal factor gives
$
 (F_U)=I_U^p, quad nu(F_U)=p wt(U), quad jet(F_U)=alpha(U).
$
For $[k]U$ the same construction applies. Raise the ideal identity at $j=k$ to the $p$-th power to obtain
$
 (F_U^k c_k^p)=(F_([k]U) a_k^p).
$
The generators differ by a unit. Applying $jet$, all terms multiplied by $p$ vanish, so $alpha([k]U)=k alpha(U)$.

Suppose now that $U=(x,y)!=O$. It has order $p$, so $y!=0$. Write $F_U=g+h Y$ and suppose its jet zero. The odd degree $nu(F_U)=p$ forces $h!=0$ and $deg h=(p-3)/2$. Vanishing of the next coefficient forces $deg g<=deg h$, allowing also $g=0$. Since $F_U$ divides $(X-x)^p$, taking the norm under $Y mapsto -Y$ shows that $g^2-h^2 f$ divides $(X-x)^(2p)$ in $K[X]$. Its degree is exactly $p$, whence
$
 g^2-h^2 f=c(X-x)^p quad "with" quad c in K^times .
$
If $h(x)=0$, this forces $g(x)=0$, so $F_U$ vanishes at $-U=(x,-y)$. This is impossible since $F_U$ divides $(Y-y)^p$, which is nonzero there. Hence $g,h$ are coprime, as any common irreducible factor would divide $X-x$. Differentiating the displayed polynomial identity gives $h ∣ 2g g'$, and therefore $h ∣ g'$. The degree comparison forces $g'=0$. Since $deg g<p$, the polynomial $g$ is constant. Perfection of $K$ now makes $h^2 f=g^2-c(X-x)^p$ a nonzero scalar times the $p$-th power of a linear polynomial. This contradicts separability of the cubic $f$.
]

For the required digit, compute $alpha(U),alpha(V)$ by two binary chains and form $frac(alpha(V),alpha(U))$. If $V=[k]U$ with $0<=k<p$, this is the prime-field element $k$. Take the canonical integer $c$ given by the constant coefficient in the input power basis, and verify $c<p$ and $[c]U=V$. Success supplies the digit, and failure proves absence by the lemma. This computation costs $O(log p)$ field operations counting an inversion as one operation, apart from the polynomial-time coordinate reading. Computing the inverses by powering to $q-2$ gives $O(b log p)$ field multiplications and still polynomial bit cost. All ideals and polynomials of degree comparable with $p$ occur only in the proof.


== Choosing the radix <grp-radix>

We turn to the residual pair $P,Q$ killed by $n$. If $P=O$ return order one, with scalar zero exactly for $Q=O$. This also handles $n=1$. Henceforth $P!=O$.

A *signed polynomial* in this section has coefficients in ${-1,0,1}$ and degree below $h=2d$. It can be written as
$
 A(X)=sum_(i in S) X^i-sum_(i in T) X^i,
 quad S,T subset.eq {0,...,h-1}.
$
The polynomial is nonzero exactly when $S!=T$. We call $D$ safe for $n$ when $gcd(A(D),n)=1$ for every nonzero signed polynomial $A$. This unit condition, including all possible small combinations of powers, will allow both the construction of geometric coordinates and a direct solution in a collision case.

#lemma[Safe odd radix][
If $0<n<=2^b$ and all prime divisors of $n$ exceed $T_0$, one of the $U_0$ integers
$
 D=2^w+1+2j quad (0<=j<U_0)
$
is safe. Every successful choice is odd and satisfies
$
 gcd(D,n)=1, quad 2^w<D<2^(2w+9), quad 2^b<D^d .
$ <grp-radix-bounds>
The choice can be made deterministically in time $2^(O(w))$ and space polynomial in $b$.
]

#proof[
Fix a prime divisor $ell$ of $n$. The candidate integers are pairwise distinct modulo $ell$ since their differences have absolute value below $2U_0<ell$. For a pair of distinct subsets, some coefficient of the signed polynomial is $1$ or $-1$, so the reduction modulo $ell$ remains nonzero. It has fewer than $h$ roots. There are at most $4^h$ ordered subset pairs, and $n$ has at most $b$ distinct prime factors by its size. Thus at most $b h dot 4^h=U_0-1$ choices can fail, counting repetitions freely.

Oddness and the lower bound are immediate. The trial bound gives $D<=2^w+1+256 dot 2^(2w)<2^(2w+9)$. Since $h>=2$, the test includes $A(X)=X$, giving the gcd condition. Also $w d>b$, so $D^d>2^b$.

Enumerate $j$ and pairs of binary masks of length $h$, testing gcds directly. A signed value can be represented modulo $n$ by the first unsigned sum plus $n$ minus the residue of the second. Every power and unsigned sum used in this calculation has $O(h(w+1)+bits(h))$ bits, polynomial in $b$. The search scans at most $U_0 dot 4^h$ pairs, using just the current masks, a candidate, counters and polynomially many scratch bits. Since $d a<=2w$, this is within the claimed bounds. The prime divisors of $n$ are used only in the existence proof.
]

For a point $R$ killed by $n$, put $R'=[2^(-1) mod n]R$. The residue is computed by extended Euclid because $n$ is odd. We have $[2]R'=R$ and $[n]R'=O$, and the two points have the same order. A nonzero such $R$ has order exceeding $C_0$, since its order is a divisor of $n$ larger than one. Any integer prime to $n$ acts invertibly on all points killed by $n$. Consequently the $h$ points
$
 [D^i]R' quad (0<=i<h)
$
have this same order, and no nonzero signed combination of them vanishes. In fact such a combination is $[A(D)]R'$ with $A(D)$ a unit modulo $n$. Here a nonzero signed combination means one with at least one nonzero coefficient.

== Mixed relations <grp-mixed>

Suppose now that the order $r$ of the residual base $P$ has been recovered. The prefix calculation below supplies the order using just the first list of powers. If $Q=O$, return zero. Otherwise test all pairs $A,B$ of nonzero signed polynomials for
$
 [A(D)]P+[B(D)]Q=O.
$ <grp-relation>

#lemma[Consequence of a mixed relation][
A successful test gives the least residual logarithm. If no test succeeds then the concatenation of the two lists
$
 ([D^i]P')_(0<=i<h), quad ([D^i]Q')_(0<=i<h)
$
admits no nonzero signed combination equal to $O$.
]

#proof[
On success, the inverse of $B(D)$ modulo $n$ gives
$
 Q=[-A(D) B(D)^(-1) mod n]P .
$
Thus reduction of this scalar modulo $r$ gives the least nonnegative scalar. The point equality tested in the search already certifies the solution. This implication makes no prior membership assumption. In particular it applies to $Q=P$ using $A=1$, $B=-1$, and it does not require $P$ to generate the ambient group.

On failure, any relation between the two lists with both coefficient blocks nonzero would yield the tested equality on doubling. A relation confined to one list was excluded by safety. These exhaust all nonzero signed combinations.
]

There are at most $16^h$ pairs to test. Compute the two point sums using the current masks, or multiply the points by the corresponding reduced signed values. The same polynomial storage and $2^(O(w))$ time bounds apply. A relation can therefore be handled before invoking any two-point sum.

== The required box evaluations <grp-boxes>

We give the interface with its exact promises. A later construction specifies the field-valued summands. For purposes of the group argument any summands with the stated support suffice.

*Numerical parameters.* Let $0<n<=2^b$ with $p ∤ n$ and every prime factor of $n$ greater than $C_0$. Let $D$ be odd, relatively prime to $n$ and satisfy the inequalities in the safe odd radix lemma. The stronger cutoff $T_0$ was needed to find $D$. It is no longer needed for evaluating a box.

*A digit box* has vectors $l,B in ZZ^d$ satisfying $0<=l_i$, $0<B_i$ and $l_i+B_i<=D$ for every $i$. Define
$
 cal(B)(l,B) &= {x in ZZ^d : l_i<=x_i<l_i+B_i " for all " i}, \
 val_D (x)&=sum_(0<=i<d) x_i D^i .
$
Call $x$ a valid digit vector if $0<=x_i<D$ for all $i$. Each reader returns a field element. It may receive an additional prefix endpoint $t$ with $0<=t<=n$, although the construction can ignore it.

*Costs and totality.* On the numerical parameters and every digit box as above, both readers must run in time $2^(O(w))$ and space polynomial in $b$, uniformly in all rational point arguments. This includes identities, arguments outside the stated cyclic subgroup and cases where a nonvanishing promise fails. There must be a deterministic algorithm on the encoded data, with no external table depending on the instance. A proof of a mathematical promise below is never an input.

*Correctness on promised calls.* Assume in addition that $D$ is safe for $n$. For each of the following two sets of point promises the corresponding reader must agree with a sum of a $K$-valued marker $f$ on valid digits. Here agreement means
$
 "reader"(t,l,B)!=0
 quad <==> quad
 sum_(x in cal(B)(l,B)) f(x)!=0
$ <grp-agreement>
for every valid box and every allowed $t$. A nonzero scale depending on the box is immaterial.

+ *Order.* The point $P$ is nonzero with $[n]P=O$. No nonzero signed combination of the $h$ powers of $P'$ above vanishes. The required support is
  $
   f(x)!=0 quad <==> quad [val_D (x)+1]P=O .
  $ <grp-order-support>
+ *Logarithm.* The points $P,Q$ are nonzero, $[n]P=[n]Q=O$, and $Q in ⟨P⟩$. No nonzero signed combination of the concatenated $2h$ powers of $P',Q'$ vanishes. The required support is
  $
   f(x)!=0 quad <==> quad [val_D (x)]P=Q .
  $ <grp-log-support>

The second promise permits the proof of the marker identity to work within an odd cyclic group generated by $P'$. Its order need not equal $n$. The group procedure never tests membership to decide whether to call the second reader. Termination and the uniform cost bound on nonmembers are therefore essential.


== Isolating one solution <grp-controller>

There is a direct multiplicative precedent for doubling, bisection and recovering the order with the inverse of the base as target in #prior("SulmoneJarvis", loc: "§2, Lemma 2.3, Proposition 2.4 and Remark 2.5"). Here the weights may vary by digit vector and the returned scale may vary by box. We prove the exact property we use.

For a prefix length $0<=t<=n$, write $t=sum_(i<d) y_i D^i$ in base $D$. This is possible even at $t=n$ since $n<D^d$. For every index $i$ with $y_i>0$, take the box
$
 x_j in cases(
   [0,D) & "if" j<i,
   [0,y_i) & "if" j=i,
   [y_j,y_j+1) & "if" j>i.)
$
All lengths are positive. The boxes are disjoint because $i$ is the highest digit where $x$ differs from $y$. They cover exactly the valid vectors with $val_D (x)<t$, since the highest differing digit determines the comparison. Indeed the total contribution of all lower digits to the difference has absolute value at most $D^i-1$. Successive Euclidean division by $D$ gives a bijection of the valid vectors with the integers in $[0,D^d)$. This proves the claimed coverage also at $t=0$, when there are no boxes. Generating the boxes uses at most $d$ choices of $i$ and polynomial-time digit arithmetic. It never loops over the points in a box.

Add the field elements returned for these at most $d$ boxes and test whether the sum is nonzero. Call the resulting bit $H(t)$. Under the applicable promises it is false on an empty solution set within the prefix. With exactly one solution it is true, because exactly one box contains that solution and its sum has exactly one nonzero term. These implications use only agreement with zero. Several solutions can cancel within a box or across boxes.

#lemma[First successful prefix][
Suppose the solution indices are $k+j r$ for integers $j>=0$, where $0<=k<r<=n<=2^b$. Assume $H(t)$, for $t<=n$, is false on an empty prefix of solutions and true on one with a single solution. Its other values may be arbitrary. The index $k$ can be found with at most $2b+1$ prefix tests. The same procedure terminates within that budget for every possible set of bit answers.
]

#proof[
Use the clamped test $H_*(s)=H(min(s,n))$. For $s<=2k+1$ it is true precisely when $k<s$. Indeed $k<n$ and the next possible solution is $k+r>=2k+1$, excluded even at the rightmost such endpoint.

Choose the least $j in [0,b]$ with $H_*(2^j)$ true. If no such $j$ exists, report failure. Under the hypotheses, take the first power of two strictly greater than $k$. It is at most $2^b$ and at most $2k+1$, including the case $k=0$. All preceding powers give false and this power gives true. Thus the selected power is precisely that one regardless of later cancellation.

Bisect $[0,2^j)$ using the same clamped test on each midpoint, retaining the lower half on true and the upper half on false. Throughout, the upper endpoint is at most $2k+1$, so the retained interval always contains $k$. After $j$ steps its length is one. The least successful exponent can be found by an ordinary counted loop, for instance scanning all $b+1$ exponents in descending order and overwriting on each success. There are at most $b$ bisections regardless of the bit values, and all tested endpoints are clamped at $n$.
]

#theorem[Reduction to the two readers][
Given the uniformly bounded readers and their promised agreements, there is one deterministic procedure for all represented inputs computing the order, membership and least logarithm in time $2^(O(w))$ and space polynomial in $b$.
]

#proof[
Apply the common annihilator calculation and the coprime and primary reductions. On the residual nonzero base, choose the safe radix. The order promises hold by the single-list argument. Writing $r=ord(P)$, the order condition at integer index $i$ is $[i]P=-P$, whose solutions are $r-1+j r$ for $j>=0$. Since $r ∣ n$, the first successful prefix lemma recovers $r-1$. Add one. A failure default, such as returning order one, is unreachable here.

After the zero-target and mixed-relation exits, apply the logarithm reader. If $Q$ is a member, the logarithm promises hold and the solutions have the form $k+j r$ for the least $k$ in $[0,r)$. The same prefix procedure recovers $k$. Return a candidate from this procedure only after verifying $k<r$ and $[k]P=Q$. Return absence on failure or a failed check. If $Q$ is outside the subgroup, the test bits may be arbitrary and every possible candidate fails the point equality. This establishes both directions of the membership decision without any membership promise on the input.

Finally recombine the local answers as in the projection lemma. This gives the actual order of the initial base and the least nonnegative scalar when it exists. There are at most two prefix searches and hence at most $(4b+2)d$ individual box requests in this procedure. Every other loop described above takes at most $2^(O(w))$ time and polynomial space. Only the current box and field accumulator need be retained while generating a prefix sum. The number of stored projection and digit states, the lengths of their coordinate vectors and the bit lengths of all local indices are polynomial in $b$. The bounded readers can reuse the same workspace across calls. This proves the total resource bounds.
]

*Lean correspondence.* The polynomial height and Frobenius arguments use GroupHeight, GroupEndDegree and GroupFrobenius. The torsion algebra and its dense implementation are in the GroupTrace, GroupDense and GroupBlock families. The primary and slope arguments use the GroupDigits, GroupStreaming and GroupMiller families. GroupSignedRadix through GroupSignedCollision handle the two lists of powers. The mathematical interface is ExactBoxes in GroupTateBackend, applied to the guarded procedure of GroupGuarded. Its separate program interface is BoxPlan in GroupRAMBoxes. The abstract agreement can depend on the prefix bound $t$. In the constructed program the reader does not consume $t$, and the prefix procedure chooses the boxes from it. The files GroupRAMSchoof and GroupRAMComplete connect the uniform computation with the mathematical answer. The arithmetical proof of a prefix budget bounds requests of the stated search procedure. It does not count a reduction step of Lean as a machine operation. The uniform program and machine bounds also account for the representation and possible recomputation of intermediate values. The box agreement and the cost of computing each reader are the outstanding hypotheses of the reduction theorem in this section, addressed by the subsequent constructions.

