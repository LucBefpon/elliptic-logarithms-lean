#import "common.typ": *

= Recovering the box value by short scans <recover>

We now turn the simultaneous identity into an algorithm. For the moment suppose we have the following subroutine. For fixed $ell$, a basis-variable value $z$, a branch $sigma$, and $0<=j<=H$, it supplies the single scalar
$
 [S^j] B_sigma, quad B_sigma=sum_(x in cal(B)) f_(J_H)(x), quad
 J_H=FF_ell [S] \/ (S^(H+1)).
$ <recover-request>
The model used in $f_(J_H)$ is that branch of the path ending at the integer lifts evaluated at $Z=z$. The subroutine will be constructed below. It does not clear denominators. In particular the jet $B_sigma$ does not include weights for changing the ordinates.

== Choice of auxiliary characteristic <recover-cut>

For clarity we give one explicit set of upper bounds, including the later allowance for the subroutine. Put
$
 U &= 2+m+m^2, quad V=(H+4)^11+1, \
 D_1 &= m H+A_0 dot 2^(20m+54) H+H, \
 D_2 &= 6H^2+U V H + (V + 2U V H) + H+1 .
$
Let $M_0=H^2+H(H+2H^2)$ as in @geo-access. The cutoff is
$
 C_1 &= 16+8 dot 2^m + H+(H+4)H+H^3+(H+1)M_0, \
 C &= C_1+J+D_1+D_2+4 .
$ <recover-cut-formula>
Every prime $ell>C$ satisfies the inequalities of @geo-access and @geo-nodes, as well as $J,D_1,D_2<ell-1$. In the algorithm we restrict to $ell<N=16(C+J+4)^2+1$. This cutoff is fixed before choosing any such prime. Its magnitude is $2^(O(w))$. The construction does not exclude primes dividing a particular input value.

== Two nested interpolations <recover-samples>

#prop[Auxiliary evaluation][
Assume the coefficient requests in @recover-request are answered correctly. For every prime $C<ell<N$ and every $z in FF_ell$, we can compute $P(z) mod ell$ in a fixed number of nested scans of lengths $2^(O(w))$, with polynomially many bits of storage outside the subroutine.
]

#proof[
Choose the nodes and the paths in @geo-nodes. In particular the lifted constants $c_i,c_(i j)$ start at one, independently of their values at the endpoint. Reduce $P_z (S)$ modulo $S^(H+1)$. The two specializations lemma of @clear-ordinate and simultaneous clearing give
$
 P_z (S) equiv sum_sigma
  lr((product_i omega_i^(sigma_i))) W(cal(E)_sigma)^(A_0) B_sigma
  quad mod S^(H+1).
$
Here the $A_0$th power belongs *inside* the sign sum, since the clearing product can depend on the ordinates. Within a branch it is independent of the digit vector.

Let $tilde(Y)$ denote the degree-at-most-$H$ representative of any jet $Y$. For each branch use the ordinary polynomial
$
 N_sigma (S)=
 lr((product_i tilde(omega_i^(sigma_i))))
 W(tilde(cal(E)_sigma))^(A_0) tilde(B_sigma).
$
The mass estimate for $W$ proves $deg N_sigma<= D_1$. Its reduction is the corresponding term of the jet identity. Its value at $S=s!=0$ is obtained from the scalar access of @geo-price, the recurrence in @geo-pool, and the ordinary sum
$
 tilde(B_sigma)(s) = sum_(j=0)^H s^j [S^j] B_sigma .
$
The formula remains valid even if $W(tilde(cal(E)_sigma)(s))=0$. All multiplication here is evaluation of polynomials.

Extract each $[S^j] N_sigma$, $0<=j<=H$, by the sum over $FF_ell^times$ in @geo-access. The degree bound prevents contributions at larger congruent indices. After summing over signs, these low coefficients are those of the ordinary polynomial $P_z$ because $deg P_z<H$. Their sum is $P_z (1)=P(z)$. In particular one never evaluates a residue class modulo $S^(H+1)$ at a nonzero scalar by a purported ring map.

The outer loop uses $(H+1)2^m (ell-1)$ branch samples. Inside, each evaluation of $tilde(B_sigma)(s)$ uses at most $H+1$ coefficient requests. All other accesses, loops and memory are bounded as in @geo-price and @geo-pool, using the input powers at $z$ and ordinary arithmetic modulo $ell$. These operations have the asserted size and storage bounds provided $ell$ itself is $2^(O(w))$, as will hold in the scan below. More generally the number of iterations is polynomial in $ell$ and $2^w$.
]

Apply the same coefficient formula a second time in the independent variable $Z$. For $0<=j<=J$,
$
 [Z^j]P mod ell=-sum_(z in FF_ell^times) z^(ell-1-j) P(z)
 quad "in" FF_ell ,
$
since $deg P<=J<ell-1$. This yields one auxiliary residue of one signed integer coefficient. It involves only repeated evaluation, with no storage proportional to the degree in either polynomial variable.

== Enough primes without a prime table <recover-primes>

Set
$
 u=C+J+4, quad N=16u^2+1.
$
For $0<=i<N$, set $m_i=i$ if $i>C$ is prime, and $m_i=1$ otherwise. Primality in this range can be determined by trial division. In particular we may regenerate each modulus as needed.

#lemma[Prime supply][
The positive pairwise coprime moduli satisfy
$
 M=product_(i<N) m_i >= 8 dot 2^J .
$
]

#proof[
Let $a=8u^2$. The central binomial coefficient is at least $4^a/(2a+1)>2^a$, by maximality among the coefficients of $(1+X)^(2a)$ and $2^a>2a+1$ for $a>=4$. For each prime $s$ its valuation is
$
 sum_(j>=1) lr((floor(2a/s^j)-2floor(a/s^j))) .
$
This follows by counting the multiples of the successive prime powers in the factorials. Each summand is zero or one, with no contribution for $s^j>2a$. Thus the full prime-power contribution of each $s$ is at most $2a$. If at most $u$ primes were at most $2a$, the binomial coefficient would be at most
$
 (2a)^u=(16u^2)^u<=2^((4+2u)u)<=2^a ,
$
using $u<=2^u$. This is a contradiction. Removing the primes at most $C$ from the scan leaves more than $J+3$ primes, proving the claim. The modulus one is harmless at all skipped indices.
]

== Signed Chinese remaindering <recover-signed>

#lemma[Reconstruction with short registers][
Given residues $r_i in [0,m_i)$ of an integer $c$ with $8 abs(c)<=M$ modulo the $m_i$, one can compute $c mod p$ using $O(log N+log p)$ auxiliary bits and polynomially many operations in $N$ and $log p$, in addition to the cost of regenerating the residues. The integer $p>=2$ need not be coprime to $M$.
]

#proof[
For the proof set $M_i=M/m_i$. For $m_i>1$ compute the least nonnegative residue
$
 d_i equiv r_i M_i^(-1) mod m_i ,
$
using modular products omitting $i$, followed by extended Euclid, keeping the coefficient of $M_i$ reduced modulo $m_i$ at each step. Alternatively try the $m_i$ possible residues for the inverse. Set $d_i=0$ for $m_i=1$. By reducing at each modulus,
$
 sum_i d_i M_i=c+h M quad "for some" h in ZZ.
$
Pairwise coprimality justifies combining the congruences. We need the correction $h$ to reduce this identity at $p$. Put
$
 R=32(N+1), quad T=sum_i floor(frac(R d_i,m_i)).
$
Since $M_i/M=1/m_i$ we have
$
 0<= h+frac(c,M)-frac(T,R)<= frac(N,R)<1/32 .
$
In particular $abs(T/R-h)<=1/8+1/32<1/2$. Thus
$
 h=floor(frac(2T+R,2R)).
$
The signed coefficient is now obtained modulo $p$ as
$
 lr((sum_i (d_i (M_i mod p) mod p)-h(M mod p))) mod p.
$
Only modular products are required, including for $M_i mod p$. No inverse of $m_i$ modulo $p$ occurs.

For the register count, every partial fixed-point sum is bounded by $N R$, and every unreduced partial sum of the reduced terms at $p$ is at most $N p$. Modular products require only the current index, modulus and a bounded number of registers of the stated lengths. All are regenerated by nested scans. Repeated trial division and extended Euclid in these ranges have polynomial cost. Even if we recompute a digit for each of the two sums, the number of residue requests is at most $2N$.
]

Apply the lemma to each $[Z^j]P$ for $0<=j<=J$, using the prime supply and the coefficient bound of @clear-height. Accumulate the resulting residues times $alpha^j$ directly in $K$, where $alpha$ is the class of $Z$ in the specified basis. The sum is $P(alpha)$. The common factor $W(cal(E))^(A_0)$ in this value is nonzero under the point promises, giving @grp-agreement. This argument covers a prime field represented in degree one as well. The basis *polynomial* is part of the input, so reduction in $K$ need not recover a large integer representative first.

All enclosing counts are bounded by a fixed polynomial in $ell,N,H,J,2^m,3^m$, hence by $2^(O(w))$ for the primes actually scanned. The input and arithmetic data held across a call are polynomial in $b$. When a point promise is false, use the same bounded operations with total inverses, taking the inverse of zero to be zero, and the prescribed default coordinates. Every loop length and precision was fixed by the numerical bounds. The correctness implication is needed only on the promised inputs.

*Lean correspondence.* The coefficient and endpoint statements are in #raw("LiftBranch"), #raw("LiftChart"), #raw("LiftTransfer"), #raw("LiftBasis") and #raw("LiftCRT"). #raw("PrimeSupply"), #raw("SignedCRT") and #raw("CRTRound") prove the integer scan, including its sign correction. The common numerical plan is #raw("LiftPlan") and #raw("LiftRadix"). The $D_2$ allowance is instantiated by #raw("LaurentPolynomial") and #raw("LaurentRadix"). The remaining mathematical premise is precisely the unscaled coefficient request.
