#import "common.typ": *
#let bits = math.op("bits")
#align(center)[
  #text(size: 8.8pt, tracking: 1.45pt, fill: rgb("#435365"))[RESEARCH PREPRINT]
  #v(0.8em)
  #text(size: 21pt, weight: 650, fill: rgb("#172f46"))[Deterministic elliptic curve logarithms\
  over finite fields in polynomial space]
  #v(0.6em)
  #text(size: 11.6pt)[A reduction to incomplete quadratic sums and its verification in Lean]
  #v(0.2em)
  #text(size: 9.8pt, fill: rgb("#435365"))[15 December 2026  #h(0.7em) · #h(0.7em) AI-assisted research  #h(0.7em) · #h(0.7em) For independent review]
]
#v(0.7em)
#block(inset: (x: 4mm, y: 2mm))[
  #set text(size: 10.4pt)
  *Abstract.* Let $E$ be a smooth Weierstrass curve over a field of $q$ elements given in a polynomial basis, and write $b_0=floor(log_2 q)+1$. We prove that a single deterministic classical Turing machine finds the order of $P in E(FF_q)$ and the least logarithm of an arbitrary $Q$ to base $P$, or reports nonmembership, in $2^(O(sqrt(b_0 ln b_0)))$ steps and polynomial space. All characteristics and extension degrees are allowed. The algorithm constructs a weighted test supported on scalar relations. It evaluates sums of the test on digit boxes by simultaneous denominator clearing and a finite theta expansion along an algebraic deformation. A shift of the exponents reduces coefficient recovery to counting one quadratic label at a time. We give a deterministic algorithm for incomplete rational quadratic sums in $r$ variables using $L^(O(r+1))$ bit time and $L^(O(1))$ space, where $L$ charges the requested absolute precision in bits. A concurrent preprint and its Chinese companion state both asymptotic rates. We give a different proof with end-to-end Lean verification down to single-tape transitions, and a separate finite reduction from general quadratic sums to bilinear sums.
]
#v(0.2em)
= Results and proof strategy <intro>

#theorem[Elliptic logarithms][
There are absolute integers $C,D$ and a fixed deterministic single-tape machine with the following property. Let $p$ be a prime and $f in FF_p[Z]$ a monic irreducible polynomial of positive degree $e$. Put $K=FF_p[Z] slash (f)$, $q=p^e$ and $b_0=bits(q)=floor(log_2 q)+1$. Supply a smooth equation
$
 y^2+a_1 x y+a_3 y=x^3+a_2 x^2+a_4 x+a_6
$
over $K$ and any two of its rational points $P,Q$, including the point at infinity. The input is the fixed-width binary record of @wire-width. The machine outputs the least positive $r$ with $[r]P=O$, together with
$
 cases(
  k+1 & "if" 0<=k<r " and " [k]P=Q,
  0 & "if" Q in.not ⟨P⟩ .)
$
Its number $t$ of successful transitions and the number $s$ of cells in an interval containing the input, output, work and head throughout satisfy
$
 t<=2^(C sqrt(b_0 ln b_0)), quad s<=(b_0+1)^D .
$
The same inequalities hold with the input length in bits in place of $b_0$.
]

For the concurrent statements and the scope of our contribution see @prior-concurrent. The machine receives no group order, factorization, membership promise or auxiliary data. Its head starts and finishes at the left boundary, and the output is the entire final nonblank word. Valid presentations and points are promised. In particular we do not charge for converting a different representation of an abstract finite field. The proof is completed in @mach-end. The interest of the estimate lies in its asymptotic dependence on the bit length. We do not give practical crossover sizes or an optimized leading constant.

#pagebreak(weak: true)
#theorem[Incomplete quadratic sums][
For a symmetric rational matrix $A$ of size $r$, a rational vector $v$, a rational $c$, integer origins $a_i$ and positive integer lengths $B_i$, consider
$
 sum_(x in ZZ^r, forall j : a_j <= x_j < a_j+B_j) exp lr((2pi i (1/2 x^T A x+v^T x+c))).
$
A single deterministic machine returns a complex rational approximation with absolute error at most $2^(-t)$ in $L^(O(r+1))$ steps and $L^(O(1))$ cells. Here $L$ is the length of the binary request plus $t+2$, with $t$ a nonnegative integer. All constants are absolute.
]

The detailed statement in @num specifies the coding. The dyadic corollary in @num-bound also handles empty boxes and the unhalved quadratic convention. The algorithm handles singular and indefinite matrices, arbitrarily large translations and complete cancellation. The error bound is on the unnormalized sum. We need the dimension dependence even when requesting only constant absolute accuracy.

== Where the exponent comes from <intro-rate>

Break an unknown scalar into $d$ digits of $O(w)$ bits. Up to the rounding in @grp-input one should think of
$
 d asymp b_0/w, quad w asymp sqrt(b_0 ln b_0).
$
The exhaustive search would have a cost exponential in the product $d w$. Our reduction spends $2^(O(w))$ operations on small auxiliary parameters and calls the second theorem in dimension at most $13d$ with $L$ polynomial in $b_0$. This gives a total time bound
$
 2^(O(w)) b_0^(O(d+1))
   = 2^(O(w+d ln b_0)) = 2^(O(sqrt(b_0 ln b_0))).
$
The distinction between a polynomial in $2^w$ and a polynomial in $w$ raised to a multiple of $d$ runs through the argument. A factor $(2^w)^d$ at any step would destroy the bound. Storage presents a different constraint. Even a table of length $2^w$ need not fit. Computations with many terms are organized as scans that can regenerate their data.

== Why a sum can find a logarithm <intro-marker>

In the main residual problem $P$ and $Q$ are killed by an odd integer $n$ prime to the characteristic. For an index representing a point $R$, one has a signed scalar $s_1$ vanishing exactly at $R=O$, and corresponding scalars $s_j$ at $[j]R$. The multiple $s_n$ vanishes identically. A formal quotient $s_n/s_1$ suggests a test for $R=O$, but the desired value is precisely where division is undefined. Moreover, vanishing at an intermediate multiple can occur even when $R$ is nonzero.

The solution in @marker is to build two expressions $A,B$ for which $s_1 A=B s_n$, without ever dividing by $B$. On the locus $s_1=0$ a second law with nonzero weights $u_j$ gives
$
 u_1 A=n B u_n, quad B!=0 .
$
Thus $A$ is supported exactly where required. It need not equal one there. We use $R=[j]P-Q$ for a logarithm and $R=[j+1]P$ for the order, with candidate integer $j$. A signed collision among the auxiliary points can obstruct the formulas. The radix choice and the separate collision calculation in @grp-radix and @grp-mixed handle this possibility.

Even a correct marker can cancel against itself in a sum with more than one solution. If the least logarithm is $k$ and the order is $r$, the next one is $k+r>=2k+1$. The first power of two strictly greater than $k$ is at most $2k+1$. So doubling the prefix length until success and then bisecting only needs reliable tests on prefixes containing at most one solution. For example, for $r=11$, $k=6$, and an upper bound $n=33$, the prefixes of lengths $1,2,4$ are empty and length $8$ contains exactly one solution. The length-$24$ prefix contains two solutions whose weights could cancel. Its answer has no bearing on the search. A prefix partitions into at most $d$ independent digit boxes. A final group equality check rejects spurious answers when the membership premise used in proving the marker law fails.

== How the sum is evaluated <intro-path>

The essential point is to keep the number of *free summation indices* linear in the digit count. A rank-two normalization gives the finite group identities at all multiples. A higher-rank description expresses the large indices as affine functions of digits with small coefficients. The latter includes quadratically many pair constants. These are parameters of the phase, so they introduce no new summation axes.

Two expressions for the same homogeneous values serve different purposes. One uses only arithmetic operations, starting with signed seeds, and admits a common clearing polynomial for an entire box. It gives degree and coefficient bounds. The other is a finite theta expansion on an auxiliary curve over $FF_ell[S] slash (S^(H+1))$. It makes dependence on the summed arguments explicit. A polynomial path, the simultaneous clearing identity and two outer interpolations connect the expressions. This recovers the specialization of a bounded-degree polynomial, with no appeal to convergence of a theta series at the input curve. At an auxiliary sample, positive shifted exponents prevent a vanishing unit representative from invalidating the calculation. One integer-valued quadratic label then suffices. Fourier inversion and rounding convert its multiplicities to the required field sums.

To evaluate the Fourier sums we approximate sharp boundaries by signed combinations of sampled Gaussians with small total absolute error. A short integral isotropic frame controls every coordinate of a transformed Gaussian. Factoring the transformation into elementary moves both fixes the multiplier's sign and gives bounds on all intermediate bit lengths. The resulting lattice sum can be truncated to a box of polynomial side lengths at the requested accuracy. The passage from these formulas to one physical transition table is part of the proof.

== A small example of the coefficient step <intro-example>

Consider a simplified one-variable request in $FF_7[S] slash (S^3)$ with $U=1+S$,
$
 B=sum_(j=0)^2 S^(j(j-1)/2) U^(j-1) = U^(-1)+1+S U .
$
The exponent $-1$ causes a problem if one tries to substitute for $S$ before handling inverses. For example the evaluation $S=-1$ would request division by zero. Choose $V=2$. The ordinary polynomial $N=1-S+S^2$ represents the inverse jet. Hence
$
 B equiv N^2 (U+U^2+S U^3) equiv 2+2S^2 mod S^3 .
$
The inner sum now vanishes at $S=-1$. The factor outside is the evaluation of a *polynomial representative*. All ordinary coefficients needed for this step could be recovered by interpolation in a sufficiently large auxiliary field. The actual construction chooses that field after bounding the degrees.

At $S=2$ in this example, $U=3$ generates $FF_7^times$ and $S=3^2$. The inner sum has the integer label $F(j)=j(j-1)+j+1=j^2+1$. Its labels $1,2,5$ each occur once. The sum is $3+3^2+3^5 equiv 3 mod 7$. For every $h=0,dots,5$, the multiplicity is
$
 frac(1,11) sum_(a=0)^10 sum_(j=0)^2
   exp lr((2 pi i frac(2a(F(j)-h),11))).
$
Indeed $abs(2(F(j)-h))<=10$, so only equality survives character orthogonality. Even if each inner real part has absolute error $1/4$, rounding the final real average recovers the integer exactly. The purpose of @laurent is to make this short frequency range available on boxes with very many points.

#pagebreak(weak: true)
#outline(title: [Contents],depth: 1)
#v(1.1em)
#text(size: 12pt, weight: "bold", fill: rgb("#172f46"))[Where the space bound matters]
#v(0.3em)
#block[
  #set text(size: 9.8pt)
  #set par(justify: false)
  #table(columns: (0.85fr,1.15fr,1.75fr), stroke: none, inset: (y: 5pt,x: 4pt),
    table.hline(stroke: 0.55pt + rgb("#668299")),
    table.header([*Stage*],[*Large family*],[*Data kept at one time*]),
    table.hline(stroke: 0.25pt + rgb("#9eaebc")),
    [Group search],[Digit candidates],[Prefix endpoint and a current box],
    [Lifting],[Signed seeds and products],[Short vectors, one branch and its scalar factors],
    [Interpolation],[Long coefficient lists],[Degree bounds, current coefficient and partial sum],
    [Reconstruction],[Many primes and labels],[Current residue, target residue and short rounding data],
    [Theta evaluation],[Transformed lattice points],[A frame, its matrix data, one index and the running sum],
    [Simulation],[Successive machine states],[Live stacks on a fixed number of tracks],
    table.hline(stroke: 0.55pt + rgb("#668299")))
]
#v(0.6em)
#block(stroke: (left: 1.2pt + rgb("#668299")), inset: (left: 10pt, y: 4pt))[
  *Reading the evidence.* The main proof runs from @grp-field to @mach-end. The two subsequent mathematical sections test what can be deduced from an earlier bilinear algorithm. The verification record near the end gives the exact scope of the machine-checked claims and distinguishes earlier source files, new proofs and externally authored material.
]
#pagebreak(weak: true)
