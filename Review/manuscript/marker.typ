#import "common.typ": *
#let val = math.op("val")
#let wt = math.op("wt")

= A sparse marker for the entire box <marker>

Compare #prior("ZhangChinese", loc: "Prop. 3.1, pp. 6–7"), which telescopes a Ward identity in a universal ring before specialization. Here the joins combine contiguous sets of multiples through a tree. They use identities valid directly at the exceptional inputs.

The local equations of @geo-marker provide two pieces of information about a multiple of a point. The ordinary equation propagates a zero at the *final* multiple back through a cleared identity. The kernel equation says what remains when the *starting* value is already zero. Combining the two will give an indicator of a relation, with a nonconstant weight at the solutions. We will only expand the resulting formula into a short list of products. No iteration over the points in the digit box occurs in the algorithm.

== Two uses of the same lattice <marker-lattice>

Use the numerical and point hypotheses of @grp-boxes for the reader under consideration. Write $r=val_D (x)$ for the candidate specified by a valid digit vector $x$. In the rank-two construction of @geo-rank make the following choices.
#align(center)[
  #table(columns: 4, align: (left, center, center, center), inset: (x: 11pt, y: 3.5pt),
    stroke: none, table.hline(stroke: 0.45pt),
    table.header([Reader], [$(P_0,Q_0)$], [$v in ZZ^2$], [$pi(2v)$]),
    table.hline(stroke: 0.25pt),
    [Order], [$(P',P')$], [$(r+1,0)$], [$[r+1]P$],
    [Logarithm], [$(P',Q')$], [$(r,-1)$], [$[r]P-Q$],
    table.hline(stroke: 0.45pt))
]
Here $P'$ and $Q'$ are the halves in the odd group killed by $n$. The relevant subgroup is cyclic of odd order because the logarithm reader’s correctness promise includes $Q in ⟨P⟩$. In the order calculation $P'+P'=P!=O$. In the logarithm calculation $P'+Q'!=O$ follows from the absence of small relations. Thus both choices meet the conditions for the normalization. Set $g_0=(1,0)$, so $pi(2g_0)=P$ and $pi(4g_0)=2P$ are both nonzero. In both cases $pi(2n v)=O$.

It is useful first to work at the multiples $j v$ in $ZZ^2$. Write
$
 s_j=phi(j v)=F(2 j v), quad u_j=w_(2 j v).
$
In the notation of @geo-marker define the gate values
$
 O_(j,M) &= cal(O)_M (j v), \
 (Delta_(i j),L_(i j),R_(i j)) &=
 (Delta(i v,j v),L(i v,j v),R(i v,j v))
$
using shift $g_0$ throughout. A step gate has a positive odd multiplier $M$. A join takes the two child weights $i,j$. We will use these gates in two different regimes, with identical evaluation instructions.

== Clearing joins on the vanishing locus <marker-joins>

Form a list of leaves from the $d$ digits of $n$ in base $D$, from the least significant upwards. Omit a zero digit, keep a positive odd digit as one part, and replace a positive even digit $a$ by the two parts $1,a-1$, in that order. A part $M$ in position $i$ gives a leaf of weight $M D^i$ with numerator and denominator
$
 A=O_(D^i,M) product_(0<=h<i) O_(D^h,D),
 quad B=1 .
$ <marker-leaf>
For $i=0$ the product over $h$ equals one. All multipliers are at most $D$. The list is nonempty since $0<n<D^d$, has length at most $2d$, and its weights sum to $n$ in the integers.

Use a full binary tree on these leaves. For definiteness, start with the first leaf, and insert the remaining leaves in reverse order, each as the left child with the tree already formed as right child. At an internal vertex with children of weights $i,j$ and entries $(A_l,B_l),(A_r,B_r)$, set
$
 "weight" &= i+j, \
 B &= Delta_(i j) B_l B_r, \
 A &= L_(i j) A_l B_r + R_(i j) A_r B_l .
$ <marker-rec>
The marker $f(x)$ is the root numerator. We never form $A/B$.

#theorem[Support of the cleared marker][
For each reader under its correctness promises,
$
 f(x)!=0 quad <==> quad pi(2v)=O.
$
In particular the two choices give exactly the supports in @grp-order-support and @grp-log-support.
]

#proof[
For every vertex of weight $a$ the ordinary local equations imply
$
 s_1 A=B s_a .
$
At a leaf start at weight one and apply the odd equation successively to the $i$ factors $D$ and then to $M$. This is induction by multiplication. At a join the two induction hypotheses replace $s_1 A_l$ and $s_1 A_r$ in @marker-rec, leaving
$B_l B_r (L_(i j) s_i+R_(i j) s_j)=B_l B_r Delta_(i j) s_(i+j)$.
At the root $s_n=0$. If $pi(2v)!=O$, then $s_1!=0$ and hence $A=0$, whether or not any intermediate $B$ vanishes.

Now suppose $pi(2v)=O$. Every multiple then lies in the kernel used in @geo-marker. Every $u_j$ and every $Delta_(i j)$ is nonzero. By induction $B!=0$ and
$
 u_1 A = a B u_a
$
at every vertex, where the natural number $a$ on the right acts by its image in $K$. The step equation supplies one factor equal to its multiplier, so their product is the leaf weight. At a join the left and right terms after multiplication by $u_1$ become respectively
$
 i B_l B_r Delta_(i j) u_(i+j), quad
 j B_l B_r Delta_(i j) u_(i+j) .
$
Adding gives the asserted identity. At the root $p ∤ n$, proving $A!=0$. The induction allows individual leaf weights divisible by $p$. It requires no inverse of a leaf multiplier, a vanishing coordinate, or a specialized join factor.
]

*Size of the expansion.* A denominator is the product of the $Delta$ gates at all internal vertices in its subtree. On expanding @marker-rec, there is one product for each chosen leaf. That leaf contributes at most $d$ step gates. Each ancestor contributes the appropriate $L$ or $R$, and all remaining internal vertices contribute their $Delta$. These assertions follow immediately by separating the two terms of a join and using the denominator product on the other side. There are at most $2d$ products and each has at most $3d-1$ gates. Every step index $j$ is at most $n$ and every join has $i+j<=n$. The tree, its weight annotations and the full list of expanded products can be generated in time and space polynomial in $b$.

== Affine indices without carrying <marker-forms>

Using the rank-two arguments as they stand would introduce exponents as large as $n$ before the auxiliary computations even start. Distribute the powers of $D$ over separate axes. Use $m=2d$ axes in the order case and $m=4d$ in the logarithm case. Define an integer homomorphism $A:ZZ^m arrow.r ZZ^2$ by sending the first block of $2d$ standard vectors to $(D^a,0)$ for $0<=a<2d$, and the second block, when present, to $(0,D^a)$ in the same order. Denote the first vector of the first block by $g$. The power lists in @grp-boxes are exactly the points $pi(A b_i)$ at the axes. The signed hypothesis in @geo-grid follows. The public tuple of that section consists of polynomially many field entries. Obtain $X_i,Y_i$ by ordinary point multiplication on these lists, using the specified placeholders $(1,0)$ at $O$. Obtain $c_i,c_(i j)$ by the rank-two four-cell recurrence. Both calculations take polynomial time because $D^(2d)$ has polynomial bit length.

For $0<=j<=n$ write $j=sum_(a<d) j_a D^a$ with ordinary digits, and put $j_a=0$ outside $[0,d)$. Define a vector $z_j (x)$ in the larger lattice. Its first block has entries indexed by $0<=a<2d$,
$
 z_(j,a)(x) = epsilon j_a+sum_(i=0)^(d-1) j_(a-i) x_i,
 quad epsilon=cases(1 & "for order",0 & "for logarithm".)
$
In the logarithm case the second block consists of the entries $-j_a$. Multiplying the digit polynomials and evaluating at $D$ shows
$
 A z_j (x)=j v, quad A g=g_0.
$
The product has degree at most $2d-2$, so no term has been truncated. Each coordinate is affine-linear in the candidate digits over the integers. This remains true for every shifted sum or difference used by a gate.

Use the pullback of the homogeneous family along $A$. In every step use $z_j (x)$ in place of $j v$, and at every join use $z_i (x),z_j (x)$ for the child arguments, with shift $g$. The local expressions involve only fixed linear combinations of these arguments and $g$. Their projections under $A$ are exactly the previously used indices. The support theorem therefore holds for the new evaluation. In auxiliary rings we will use these particular *forms*, with no requirement that they be multiples of one vector there.

#lemma[Size of the requested indices][
Put $l=2w+9$, $k=5w+23$. Then $D<2^l$ and every homogeneous pair argument $z$ in a gate satisfies $norm(z)_infinity <= 2^k$ throughout the valid digit domain. All affine coefficients have $O(w)$ bits.
]

#proof[
The radix bound gives the first assertion. Each $z_j$ has norm at most $U=D+3+d D^2$. The step uses $2z_j$. A join uses the two entries of one determinant, with arguments $z_i-z_j+2g plus.minus g$, $z_i+2g plus.minus g$ or $z_j-2g plus.minus g$, together with one doubled argument from $g,z_j-g,z_i+g$. Hence the norm is at most $2U+3$. As $d<=b<2^w$ and $D<2^(2w+9)$ we have $U<=2^(5w+21)$ and $2U+3<=2^k$. The same bounds follow for the constant and linear coefficients directly from the digit formulas.
]

The box cardinality can still be as large as $D^d$. Its logarithm is bounded by $l d$. This separate bit bound, in place of the cardinality itself, will enter the reconstruction estimates.

*Lean correspondence.* The tree is the one in #raw("MathProofs.ThetaRadix"). The new gate equations and the two induction invariants are in #raw("Marker"), #raw("MarkerTree"), #raw("MarkerGates") and #raw("TateMarker"). The two affine lifts use #raw("GroupConvolution"), #raw("GroupConvolutionBounds"), #raw("GroupTateSize") and #raw("GroupTateInput"). The resource calculation later uses the actual programs for building the tree and generating the forms, including #raw("RAMRadix") and #raw("RAMTreeSize").
