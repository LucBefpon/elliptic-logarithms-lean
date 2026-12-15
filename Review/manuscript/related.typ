#import "common.typ": *
#let ord = math.op("ord")
= Relation to earlier work <related>

The historical comparison below is as of 15 December 2026. Recent preprints and research notes are compared by the results they state, with their hypotheses. We have checked the relevant statements and selected arguments. A bibliographic comparison cannot certify those external proofs or establish priority against unavailable work.

== A concurrent result with the same bounds <prior-concurrent>

The closest comparison is a release in Kaiyi Zhang's repository on 15 December 2026. The English preprint and its Chinese companion have different main statements. Both are needed for a fair comparison. Put
$
 L_q [1/2,c]=exp lr(((c+o(1)) sqrt(ln q ln ln q))).
$
The English paper #prior("ZhangEC", loc: "Thm. 1.1, §§8–9") proposes a deterministic algorithm with time $L_q [1/2,sqrt(12)]$ and $2^(O(sqrt(b_0)))$ working bits. It treats arbitrary smooth long equations in a power basis and asks for the least nonnegative logarithm or a negative answer for nonmembers. The base order is computed internally. The constant $2$ of its Theorem 1.2 concerns separate decision and evaluation problems in characteristic at least five.

The Chinese companion, dated 14 December, explicitly states the simultaneous bound of our first theorem at the level of asymptotic bit complexity #prior("ZhangChinese", loc: "Thm. 1.1, pp. 1, 16–17"). It includes all characteristics, the same field presentations, the same membership issue and no order or factorization input. Its Appendix G proposes the constant $sqrt(24)+sqrt(80)$ with *polynomial* space #prior("ZhangChinese", loc: "Thm. G.1, p. 47"). We do not establish these constants. Its Theorem A.1 also gives the rate of our numerical theorem, with a finer separation of coefficient lengths from dimension, box widths and precision.

The change of output and tape convention does not by itself give a stronger asymptotic result. A least-logarithm call on $-P$ returns $ord(P)-1$, including when $P=O$. A fixed number of work tapes can be represented by parallel tracks with marked head positions on a single tape. A constant number of sweeps per simulated step suffices to read the symbols and update all heads. With polynomial working space these sweeps have polynomial cost, which even preserves a stated leading $L$-constant.

The overlap extends to the method. Both use an elliptic net quotient at its zero, a sum supported on solutions, an interval with at most one solution, a common degeneration to a nodal cubic, quadratic exponents in the resulting theta functions, small auxiliary characteristics, Fourier inversion and Gaussian summation. In particular the doubling test for the order appears in #prior("ZhangChinese", loc: "§6.3"). There are differences in the proofs.

- In #prior("ZhangChinese", loc: "§§2–3") the quotient is extended in a universal ring and a telescoping identity uses an auxiliary shift. Sections @geo-finite and @marker work with a pair of homogeneous coordinates and a tree of identities. They propagate the value needed at a zero separately and control small signed indices by the radix construction.
- In #prior("ZhangChinese", loc: "§§4–5") the field generator and deformation use one parameter. Our @geo-theta through @recover use a common denominator built from the small signed coordinates, finite identities on truncated jets and a shift that keeps the required exponents positive under specialization. The constructions address the same obstacles of zeros, coefficient size and working storage.
- Appendix A of #prior("ZhangChinese", loc: "pp. 18–22") recovers phase along one branch of a recursion using products of Gaussian sums. Our main algorithm in @lat-reduction chooses an integral isotropic frame and realizes it by elementary transformations with prescribed square roots. Our alternative in @corr uses finite bilinear queries. It shares the idea of phase recovery and has a different selection argument.

The public Lean development #prior("ZhangECScope") is explicit about checking selected steps. For example, its reductions for the odd component use geometric hypotheses, and its estimates for the final clock take bounds on component costs as premises. See also #prior("ZhangEC", loc: "§13") and #prior("ZhangChinese", loc: "Appendix I"). We have not independently certified either manuscript. The contribution pursued here is a proof with a different realization of several steps and a complete formal derivation of the stated single-tape bounds. We make no priority claim for either asymptotic rate.

== Earlier elliptic logarithm algorithms <prior-elliptic>

The generic group bound of Shoup #prior("Shoup") is pertinent to the problem's difficulty. In a group of prime order $r$, a generic algorithm with constant success probability for a uniformly random target and a random injective encoding requires $Omega(sqrt(r))$ group-oracle calls. In our problem one can read and multiply *field coordinates*. The algorithm also evaluates expressions in auxiliary characteristics. A random-symbol model supplies neither operation.

Several earlier techniques apply directly to components of the problem. Annihilators can be computed by torsion arithmetic #prior("Schoof") #prior("SchoofSurvey"). Prime-power digit extraction goes back to Pohlig and Hellman #prior("PohligHellman"). The characteristic-primary case belongs to the line of work of Semaev #prior("Semaev") and the pairing and logarithmic derivative methods discussed by Belding #prior("Belding"). Zhu and coauthors #prior("Zhu", loc: "§3") discuss a lifting approach to characteristic-primary groups over extension fields. We use a logarithmic derivative computed in the input field. Our uses and the required modifications appear in @grp-field and @grp-reduction.

Write $b_0 asymp ln q$. Diem #prior("Diem", loc: "Thm. 2") gives an expected-time estimate on $q=u^m$ whose exponent is of order at most
$
 max( b_0/m, sqrt(b_0 m), m^(3/2)).
$
This already gives an unconditional subexponential theorem on families of extension fields. Balancing the first two terms gives a minimum for the displayed expression of order $b_0^(2/3)$ when the degree can be chosen suitably. Increasing the extension degree over a *fixed prime-field input* leaves the first term at least of order $ln p$. The expression in Joux and Vitse #prior("JV", loc: "Thm. 1"), under their Assumptions 1 and 2, includes $u^2 2^(omega (m-1)(m-2))$ with $omega$ the exponent used for matrix multiplication. Here the competing terms in the logarithm are $b_0/m$ and $m^2$, again with a best scale $b_0^(2/3)$. These calculations concern the displayed cost functions and give no lower bounds on the problems.

Semaev #prior("Semaev15", loc: "abstract") explicitly proposed the scale $2^(c sqrt(n ln n))$, with $c approx 1.69$, for elliptic curves over binary fields of degree $n$. That estimate is heuristic and comes from summation polynomials and polynomial system solving. The exponent scale itself has a clear antecedent.

For the recent literature on prime fields let
$
 T_1 = 2^(O(b_0/(ln b_0)^(1/4))), quad
 T_2 = 2^(O(b_0/sqrt(ln ln b_0))).
$
The cited papers impose $p>3$ in their prime-field elliptic statements. Here and below, “conditional” includes dependence on a specifically identified, recently proposed counting procedure. The hypotheses differ among papers.

- Kaarelson #prior("Kaarelson", loc: "Thms. 1, 7") gives a Las Vegas reduction for a promised member. The bound $p^(2/m+o(1))$ for each fixed $m$ does not justify substitution of a growing $m$. The growing-parameter theorem uses additional hypotheses (E) and (N).
- Akshima and coauthors #prior("Akshima", loc: "Cor. 2") give expected time $T_1$ for a known base order with arbitrary cofactor and promised membership. Their Appendix D describes a Lean formalization of correctness, probability and contraction queries. The time analysis is on paper and uses a contraction result. The expression $b_0/m+m b_0/sqrt(ln b_0)$ in the analysis is minimized at order $b_0/(ln b_0)^(1/4)$.
- Liu, Zhang and Ren #prior("LZR", loc: "Thm. 1.1") give deterministic worst-case time $T_2$ and space $T_1$, conditional on the specified Boolean tensor contraction in OpenAI #prior("OpenAI", loc: "Thm. D.1"), when the *whole* curve group has prime order. The IACR record lists a revision on 3 December. The mirror PDF matches its 28 November capture. We could not compare a distinct December PDF. An independent note #prior("Rincha") describes a Lean verification of the change from field bits to a group-order bound, taking termination and the time estimate as hypotheses. It explicitly leaves construction and functional correctness of the machine outside that verification.
- The research note #prior("Long", loc: "Cors. 2.3, 3.4 and Prop. 5.1") treats group structure and reusable coordinates under counting hypotheses. It includes fixed-degree extensions subject to encoding conditions. The smaller-space choice takes $T_2$ preprocessing time, $2^(O(b_0 ln ln b_0 / sqrt(ln b_0)))$ cells and $2^(O(b_0/ln ln b_0))$ time per subsequent query. The alternative with $T_1$ query time uses $T_1$ preprocessing space. The polynomial workspace of an individual contraction is measured in the size of its description.
- Saroha #prior("Saroha", loc: "Thm. 6.1") extends deterministic recovery to arbitrary prime-field curve groups in time $T_2$ and space $T_1$, conditional on Fact 2.1 and the earlier constructions. Sulmone and Jarvis #prior("SulmoneE", loc: "Thms. 3.1, 7.1") give conditional expected $T_1$ and deterministic $T_2$ bounds respectively, with the latter including membership and the least scalar. The conditional deterministic result already appears in Sulmone's earlier version #prior("SulmoneEarlier", loc: "Thm. 7.1"), released on 30 November. The time estimates here use two logarithms under the radical in $T_2$.

In particular, deterministic subexponential elliptic logarithms have already been claimed, including membership and arbitrary cofactors. The function $sqrt(b_0 ln b_0)$ is little-oh of the exponent functions in both $T_1$ and $T_2$, by the domination of any fixed power of $ln b_0$ by any positive power of $b_0$. This compares upper bounds only. We make no claim of a speedup at practical sizes and no claim about obtaining a full basis or reusable group presentation within the new bound.

== Multiplicative logarithms and the cost of changing groups <prior-multiplicative>

Two very recent antecedents deserve special attention. Sulmone and Jarvis #prior("SulmoneJarvis", loc: "§2") use doubling and bisection to find a logarithm, using the inverse of the base as the new target to find its order. Zhang #prior("Zhang", loc: "Thm. 1.1") gives the very scale under study here, with the explicit leading constant $2sqrt(6)$ in $L_q[1/2,2sqrt(6)]$, for *multiplicative* logarithms in every finite field with a power basis. Zhang's later binary-field manuscript #prior("ZhangBinary") claims polynomial time. Its Hexagon record is marked withdrawn. We draw no mathematical conclusion from that status. An anonymous preprint #prior("AnonOdd", loc: "p. 1") proposes $(p e)^(O(1))$ bit operations in odd characteristic, polynomial in the numerical value of $p$. Both of these recent claims concern multiplicative groups. No part of the proof here uses them.

A pairing transfer #prior("MOV") #prior("Enge", loc: "§4") can be effective at small embedding degree when suitable pairing data are available. A transfer into $FF_(p^s)^times$ of a cyclic group of prime order $r != p$ requires $r ∣ (p^s-1)$. The following specialization of the argument of Balasubramanian and Koblitz #prior("BK", loc: "§3") shows quantitatively why an explicit extension need not have affordable size even for prime total order.

#prop[Large embedding degrees][
For arbitrarily large $X$ there are primes $X<=p<r<=2X$ and ordinary elliptic curves over $FF_p$ of order $r$ such that
$
 ord_r (p)>floor(frac(sqrt(X),(ln X)^2)).
$
]

#proof[
Divide $[X,2X]$ into $O(sqrt(X))$ intervals of length at most $sqrt(X)$. By the prime number theorem and Cauchy–Schwarz the number of pairs $p<r$ of primes in the same interval is $Omega(X^(3/2)/(ln X)^2)$. Indeed the sum of squared counts is at least the square of the total count divided by the number of intervals, and diagonal pairs cost only $O(X/ln X)$.

Put $K=floor(sqrt(X)/(ln X)^2)$ and fix a difference $h=p-r$. This is negative and even for $X>2$. If $ord_r (p)<=K$, then $r$ divides
$
 product_(j=1)^K (h^j-1).
$
This is a nonzero integer whose absolute value has logarithm $O(K^2 ln X)$. It has at most $O(K^2)$ distinct prime divisors of size at least $X$. Each determines the pair for this $h$. Summing over the $O(sqrt(X))$ differences excludes at most $O(X^(3/2)/(ln X)^4)$ pairs. For a remaining pair the prospective trace $p+1-r$ is nonzero with absolute value at most $sqrt(p)$. It is prime to $p$, so Waterhouse #prior("Waterhouse", loc: "Thm. 4.1(1)") realizes it on an ordinary curve.
]

An explicit dense power-basis input over $FF_(p^s)$ requires $Omega(s ln p)$ bits, already exponential in the prime-field bit length in these examples. This argument concerns direct explicit-field transfer. It leaves other reductions and succinct representations open.

== Nets, deformation and quadratic sums <prior-nets>

The determinant and confluence formulas of Frobenius and Stickelberger #prior("FS") and the sigma and algebraic theories of elliptic nets #prior("Stange") are essential context. Relations between elliptic divisibility sequences and the computation of logarithms have long been explicit #prior("LauterStange"). The kernel multipliers and their symmetries have direct predecessors #prior("ABY") #prior("AKY") #prior("RobertCube"). Sections @geo-finite and @geo-theta specify signs and explain how to work across coincident points, including in small characteristic. We will require homogeneous pairs through every exceptional specialization. The construction also needs bounds on the degree, coefficient mass and number of indices of *one* expression covering an entire interval. Merely having a fast formula for one net value would still leave exponentially many values to compute.

A single linear histogram label after evaluating a polynomial phase can be counted by finite Fourier inversion. The signed reconstruction of an integer from small primes with a separate target modulus also has a substantial literature, including #prior("Bernstein"). We give the quantitative arguments so that it is possible to check which parameters are charged by value, which by bit length, and which occur in a dimension-dependent exponent.

For incomplete quadratic sums, one-dimensional algorithms due to Hiary #prior("Hiary") and Kuznetsov #prior("Kuznetsov") already have polylogarithmic costs in the length and inverse tolerance. Products give separable phases on boxes. Cai and coauthors #prior("Cai") treat complete multivariate quadratic sums over residue rings even without a supplied factorization. Bu and Koh #prior("BuKoh") distinguish tractable periodic half Gauss sums from a general exact counting problem. Those hardness results allow an exponent depending on the dimension. Likewise a magnitude estimate for an incomplete sum #prior("MW") can leave a large absolute uncertainty.

The theory of theta functions supplies the transformation laws. The cost of evaluating at reduced inputs and the cost of obtaining such inputs must both be addressed. For example, Elkies and Kieffer #prior("EK", loc: "Thm. 1.4") give a bound $2^(O(g log^2 g)) M(N) log N$ for modified theta functions in genus $g$ at a reduced point, with $M$ a multiplication cost and $N$ the precision. The precision dependence is excellent. Even the displayed dimension factor allows an extra logarithm in the exponent at the dimension needed here. See @lat-prior for the reduction literature.

A common antecedent for both approaches in @prior-concurrent is Zhang's *bilinear* estimate #prior("Zhang", loc: "Prop. 4.1"). Its proof already includes polynomial-space exact lattice reduction. Zhang's public code #prior("ZhangLean") supplies the immediate precedent for the dyadic Gaussian refinement in @grid and source for some of the verified routines. The input to our @num includes arbitrary cross terms within the same block and arbitrary diagonal terms. Diagonalizing a rational form need not preserve the integer lattice and box. Sections @grid, @lat-reduction and @num give a direct construction. A separate finite reduction in @corr adapts the supplied notes' method of correlations at comparable scales. In particular, the coarser complexity for general phases can be obtained from the numerical bilinear estimate by an additional argument. We do not claim a computational separation. The limitation proved in @lat-mask concerns a much more restricted use of bilinear phases.

== Extent of the priority claim <prior-limits>

We have found no other public proof in Lean of the complete single-tape statements in @ver-statements. This is a report on available evidence. A private development record does not establish public priority. The two results in @prior-concurrent must be considered in any novelty assessment. The validity of our theorems does not depend on the correctness, availability or priority of those manuscripts.
