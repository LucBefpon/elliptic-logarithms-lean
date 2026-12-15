#import "common.typ": *
#let bits = math.op("bits")
#let val = math.op("val")

= The binary input and output <wire>

The compact record fixes a polynomial presentation of the field, a long Weierstrass equation and two points. All coefficient lists start with the constant term.

== Meaning of a record <wire-meaning>

The record consists of two natural numbers $p,e$, six lists $c,a_1,a_2,a_3,a_4,a_6$, and two optional pairs of lists $P,Q$. Each list, including each member of a present pair, must have length $e$, with entries in $[0,p)$. The number $p$ must be prime and $e$ positive. Write
$
 g_v (Z) = sum_(j=0)^(e-1) v_j Z^j, quad
 f(Z)=Z^e-g_c (Z), quad K=FF_p [Z] \/ (f).
$
The promise requires $f$ irreducible. Put $z=Z mod f$ and $val(v)=g_v (z)$. The characteristic is $p$, the degree over the prime field is $e$, and the cardinality is $q=p^e$. The leading coefficient one of $f$ is implicit. The list $c$ records the right side of $z^e=g_c (z)$, so the lower coefficients of $f$ are the *negatives* of the listed entries modulo $p$.

In the equation below let $A_j=val(a_j)$. We require nonzero discriminant for
$
 E : quad y^2+A_1 x y+A_3 y=x^3+A_2 x^2+A_4 x+A_6 .
$
An absent pair means the point $O$ at infinity. A present pair $(u,v)$ must satisfy the equation with $x=val(u)$ and $y=val(v)$. Nonzero discriminant makes all such points nonsingular. Either point may be $O$. Membership in the subgroup is unrestricted.

== Concatenation rules <wire-grammar>

Use $u dot.op v$ for concatenation of bit strings, with individual bits viewed as one-letter strings. For a natural number $a$ the integer code $N(a)$ and the pair code $B(u,v)$ are
$
 H(0)&=0, quad H(a)=1 dot.op (a mod 2) dot.op H(floor(a/2)) quad (a>0), \
 N(a)&=0 dot.op H(a), quad B(u,v)=1 dot.op u dot.op v .
$
Thus significant bits run from low to high. The codes of $0,1,2$ are `00`, `0110`, `010110`. Associate $B$ to the right. For lists use $V([])=N(0)$ and $V([a] dot.op l)=B(N(a),V(l))$, where $a$ is the first entry and $l$ the tail. For $o$ the list of $e$ zeros, define
$
 J(O) &= B(N(0),V(o),V(o)), \
 J((u,v)) &= B(N(1),V(u),V(v)).
$
The point tag distinguishes the origin from the affine point $(0,0)$ whenever the latter is present. The compact query is
$
 F &= B(N(p),N(e),V(c)), \
 W &= B(V(a_1),V(a_2),V(a_3),V(a_4),V(a_6)), \
 I &= B(F,W,J(P),J(Q)).
$
The answer is $B(N(r),N(s))$, where $r$ is the positive order of $P$. If $Q$ is outside $⟨P⟩$, set $s=0$. Otherwise $s=k+1$ where $0<=k<r$ and $[k]P=Q$. On the numbered tape the initial state and blank letter are both numbered zero. The query and answer each begin with boundary letter one in cell zero. Subsequent bits zero and one use letters two and three respectively. All other cells are blank. The head starts and finishes at cell zero.

== Exact coverage <wire-coverage>

#prop[Interpretation of the bit strings][
Valid records correspond bijectively to problems in the coefficient model, preserving all coordinates. Both input and answer encodings are prefix-free.
]

#proof[
An initial bit zero selects an integer. Each further one consumes one digit, and a zero ends the magnitude. The recurrence for $H$ is inverted by adding the first digit to twice the decoded tail. An initial bit one selects a pair, whose two children are decoded successively. Induction on a coded tree proves that reading it with any appended suffix recovers exactly the tree and leaves exactly that suffix. The list terminator is an integer and every nonempty list is a pair. The tuple shapes are fixed and the tags recover the optional pairs. Consequently even equality after adjoining possibly different suffixes forces equality of both records and of the suffixes. The same proof applies to the answer. Passing to tapes modulo trailing blanks preserves this property because neither digit is blank.

For a valid record, the powers $1,z,dots,z^(e-1)$ are a basis of $K$ over $FF_p$. Uniqueness follows since no nonzero polynomial of degree below $e$ is divisible by $f$, and existence follows by division by the monic $f$. Map each class to the vector of coefficients of its remainder. This is an isomorphism to the coefficient model. Indeed addition acts by adding vectors, and multiplication by $z$ shifts coefficients by one place and adds the discarded top coefficient times $c$. Polynomial evaluation by successive multiplication and addition then agrees with every product. Each listed $g_v$ already has degree below $e$ or is zero. Its vector is exactly $v$, including all terminal zeros. Taking standard representatives in $[0,p)$ recovers each integer unchanged.

The isomorphism preserves the discriminant and the equation. On points it fixes $O$ and applies the same field map to both coordinates of each affine point. The chord, tangent and opposite-point rules commute with this map, so it preserves and reflects the order, membership and every scalar equality. No field isomorphism is included in the bit string.

Conversely, read out the standard residues of the defining vector, the five coefficient vectors and the present point coordinates of a represented problem. The degree $e$ is part of the presentation. A compatible monic defining polynomial of that degree has lower coefficients $-c_j$, forcing it to equal $f$. Hence the reconstructed quotient is exactly the required field. The inverse coefficient map recovers the original curve and points, which meet all the promises. The uniqueness of decoding and of standard representatives proves uniqueness of the represented problem.
]

== Examples and formal statement <wire-examples>

In degree one over $FF_5$, $c=[2]$ gives $z=2$ and $[3]$ represents three. In degree three over $FF_2$, the relation list $[1,1,0]$ means $Z^3+Z+1=0$. This cubic has no root in $FF_2$, hence is irreducible. Here $[1,0,1]$ represents $1+z^2$ in a field of eight elements.

Take now $p=3$, $e=2$ and $c=[2,0]$. The polynomial is $Z^2+1$, irreducible since $-1$ is not a square in $FF_3$. In this field of nine elements consider
$
 y^2=x^3+x+1, quad P=(1+2z,0).
$
Only $a_4$ and $a_6$ are nonzero, both equal to $[1,0]$. The abscissa of $P$ has list $[1,2]$. The discriminant is $-16(4+27) != 0$ in $FF_3$. Since $z^3=-z$, we have $(1+2z)^3=1+z$, and substitution gives zero on both sides. Thus $P$ is a nonzero self-opposite point of order two. With $Q=O$ the logarithm is zero and the answer bits are `1 010110 0110`. With $Q=(0,1)$ the target is on the curve and lies outside ${O,P}$. The answer bits are `1 010110 00`. Spaces here separate the pair tag and integer codes.

*Lean correspondence.* `GroupWireCode` defines the grammar and `GroupWirePolynomial` the interpretation. `Wire.coverage` and `Wire.language` prove the correspondence. In `GroupWire`, `ECDLP.Conclusion.ecdlp_lists` proves the output and resource bounds on this encoding with one transition table and constants chosen before the record. Behavior on malformed words is unspecified.

Two specializations reach literal Boolean words. With $e=1$ and $c=[0]$, take first $y^2+y=x^3$ in characteristic two. The tangent $y=0$ meets the curve triply at $(0,0)$, so this point has order three. The other point with the same abscissa, $(0,1)$, has logarithm two to this base. The answer bits are `1 011110 011110`. For $y^2=x^3-x$ over $FF_3$, the distinct points $(0,0)$ and $(1,0)$ are both of order two. With these as base and target we obtain `1 010110 00`. The theorem `Literal.literal` specializes the common table theorem to these two input and output strings. The kernel computes the encodings. The existence of both runs follows by proof, without simulating the large table.

== Fixed-width coefficients and the length parameter <wire-width>

Keep the list tags, point tags, header integers $p,e$ and list terminators unchanged. Replace *each* residue $x$, including the padding zeros in $J(O)$, by $x+2^h$ for $h=bits(p)$ before integer coding. The high bit follows exactly $h$ low bits, including any leading zeros of the residue. The decoding program subtracts $2^h$ from each such value. The resulting input has length $L$ in bits prior to the boundary letter.

#prop[Length comparison][
For the fixed-width encoding, let $g=bits(e)$ and let $a$ be the number of affine points among the two input slots. Then
$
 R=e(2h+5)+2, quad L=10 R+2h+2g+21+2 a,
$
so $20 b_0<=L<=94 b_0-45$. In particular $b_0<=L<=128 b_0$. The compact encoding of length $L_c$ has $b_0<=L_c^2$ and $L_c<=128 b_0$. An alternative encoding $B(N(q),I)$ also has length between $b_0$ and $128b_0$.
]

#proof[
Since $q=p^e$,
$
 e<=b_0-1, quad e(h-1)<=b_0-1, quad b_0<=e h.
$
The first two inequalities follow by taking powers of $2<=p$ and $2^(h-1)<=p$. The last uses $p<2^h$. Each fixed-width residue contributes $2(h+1)+2$ bits plus one list-node bit. Including the two-bit terminator gives $R$. There are ten vectors, thirteen external pair nodes joining fourteen components, $2h+2g+4$ header bits and $4+2a$ point-tag bits. This gives the formula. Use $e h<=2(b_0-1)$, $h,g<=b_0$ and $a<=2$ for the upper bound. The same count bounds the compact bit length from above, since omitting high markers only shortens the encoding. Even adding a pair node and the $2 b_0+2$ bits of $N(q)$ keeps it below $128 b_0$. For the compact code let $lambda(0)=0$ and $lambda(x)=bits(x)$ for $x>0$. Summing over the $10e$ residue entries, with repetitions, gives
$
 L_c=30e+2h+2g+41+2a+2 sum_x lambda(x) .
$
Consequently $240 b_0<=240 e h<=(30e+2h)^2<=(L_c-2g-41)^2$ by the arithmetic and geometric mean inequality. With a header the lower bound follows from $N(q)$ alone.
]

`EllipticLogarithm.input_length` and `EllipticLogarithm.size_bounds` prove the exact formula and sharper inequalities directly from the independent grammar. `Fixed.ecdlp_fixed` and `Conclusion.by_length` charge the respective conversions and bound both time and space in terms of either $b_0$ or the resulting input length. In each case the record supplies no supplementary group data.

*Literal checks of the fixed-width code.* The proof in #raw("FixedLiteral") specializes one machine to seven explicitly listed words. The first two curves above now have requests of length $141$ each with unchanged replies. Over $FF_4$ put $alpha^2=1+alpha$. On $y^2+y=x^3+alpha x$ take $P=(0,0)$ and $Q=(1+alpha,0)$. The tangent $y=alpha x$ gives $[2]P=Q$, and the horizontal line through $P,Q$ meets the curve twice at $Q$. Thus $P+[2]Q=O$ and $P$ has order five. The $233$-bit request has answer $(5,3)$. Over $FF_5$ the polynomial $Z-4$ has constant coefficient one, so the stored residue before padding is four. The $163$-bit request on $y^2=x^3+x$ with $P=Q=(2,0)$ returns $(2,2)$. This checks the sign and a wider marker.

Finally, for the first curve over $FF_2$, taking the point at infinity as base only, target only or both shortens the request to $139,139,137$ bits respectively. With $(0,0)$ for any remaining finite point the answers are $(1,0),(3,1),(1,1)$. The evaluation equalities are consequences of a proof of the algorithm and direct checks of the bits and group operations. They are not timing experiments.

== The quadratic loss is sharp for the compact code <wire-compact-loss>

Choose large primes $p equiv 5 mod 8$ and let $e$ be the smallest power of two at least $log_2 p$. Use $Z^e-2$, $y^2=x^3+x$ and both points at infinity. Such primes are unbounded. For any finite list with odd product $R$, every prime divisor of $4R^2+1$ is $1 mod 4$ since $-1$ is a square, and at least one is $5 mod 8$ since their product with multiplicity is $5 mod 8$. None divides $R$.

To verify irreducibility, choose $i in FF_p$ with $i^2=-1$. If $a^2=2$ then $(1+i)/a$ has square $i$ and order eight, impossible. On adjoining a square root $u$ of any nonsquare $v$ in this tower, its norm is $-v$, still a nonsquare since $-1$ remains a square. As norms preserve squares, $u$ is a nonsquare in the larger field. Each successive square root therefore doubles the degree. This proves the assertion about $Z^e-2$. The discriminant of the curve is $-64$, nonzero in these fields.

The ten all-zero vectors would contribute $10(3e+2)$ bits. The two nonzero entries, $2$ and $1$, add six bits. With the header, pairs and tags the exact length is
$
 L_c=30e + 2 bits(p)+2 bits(e)+47.
$
Put $m=floor(log_2 p)$. Then $m<e<=2m$ and $m>=2$, so $L_c<=100m$ and $b_0>=e m>=m^2$. Thus $b_0<=L_c^2<=10^4 b_0$ for these requests, with $b_0$ unbounded. For any fixed positive integer $d$ and constant $C$, taking $L_c>C 10^(4 d)$ gives $C L_c^(2d-1)<b_0^d$. If $b_0<=A L_c^alpha$ held generally for a real $alpha<2$ and $A>0$, choose $d$ with $2-1/d>=alpha$ and an integer $C>=A^d$. Raising the proposed bound to the power $d$ contradicts the last strict inequality.

#raw("CompactFamily.sharp") and #raw("CompactFamily.no_smaller_power") give these bounds using the ordinary valid-record predicate. The proof of irreducibility in #raw("CompactBinomial") uses Euler's criterion and Frobenius periods. This example concerns the size conversion only. Both points are $O$, so the answer is immediate.

*An affine variant.* A similar compression is possible even on a curve that cannot be defined over a proper subfield up to isomorphism. This variant is a separate mathematical observation. Use the same $z^e=2$, put $u=z^3$, and take
$
 y^2=x^3+z^2 x^2+2z x, quad P=(0,0), quad Q=(1,1+z).
$
Both points satisfy the equation. The automorphism $z mapsto -z$ is the unique involution of this cyclic extension of degree a power of two. It fixes every proper subfield and moves $u$, so $u$ has degree $e>=4$. The formulas for the discriminant and the invariant give
$
 Delta=64u(u-8)!=0, quad j=64 frac((u-6)^3,u-8).
$
If the involution fixed $j$, clearing denominators would give $20u^3-1296u=0$. This polynomial remains nonzero of degree at most three for every prime under consideration. Thus $j$ also has degree $e$. The two affine tags add four bits, and the six nonzero entries $2,1,2,1,1,1$ have total significant length eight. We obtain $L_c=30e+2h+2g+61<=100m$. Once again this is an encoding observation. The point $P$ has order two and $Q$ lies outside its subgroup.
