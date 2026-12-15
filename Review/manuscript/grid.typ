#import "common.typ": *
#let bits = math.op("bits")
#let ind = math.bb([1])

= Replacing the sharp cutoff by Gaussians <grid>

The box in @laurent-histogram may contain exponentially many points in the field bit length. Even a narrow neighborhood of its boundary can contain too many points to enumerate. We first express an interval indicator, to high accuracy in the sum of absolute errors over the integers, by a short *signed* sum of translated Gaussians. This norm lets us multiply the interval approximations and insert an arbitrary phase of modulus one.

Zhang #prior("Zhang", loc: "§5") gives a continuous construction using endpoint corrections. His software also contains an earlier discrete two-scale construction #prior("ZhangLean", loc: "Gaussian, Boundary, Finest"). The untruncated coefficient below is Zhang's discrete mask at squared scale $K^2$ and offset $2j-s$. In that construction a truncated rational mask is adjusted to balance the two parity sums. Here we estimate the remaining interior discrepancy by Poisson summation, retain the analytic weights until the final numerical evaluation, and give an explicit summable error at each scale.

For this section write $r$ for the number of variables, $a_i in ZZ$ for the lower endpoints and $B_i in ZZ_(>0)$ for the lengths. Use integer $n>=r$ such that $B_i<=2^n$ for every $i$. The histogram computation takes
$
 n=r+bits lr((sum_i B_i)).
$
All estimates below remain true for larger $n$. The following letters are local to this construction,
$
 g(v)&=exp(-pi v^2), quad K=256(n+1)^2, quad R=sqrt(3)K/2, \
 L&=2K^2, quad J=20+6n, quad H=32(n+1)^2, quad D=1+4L J .
$

#theorem[Signed approximation on the lattice][
Each interval $[a_i,a_i+B_i)$ has an approximation $f_i$ on $ZZ$ of the form
$
 f_i (x)=sum_lambda w_(i lambda) g lr((frac(x-c_(i lambda),s_(i lambda)))) .
$
There are at most $D$ terms per axis, with $abs(w_(i lambda))<=1$, rational centers $c_(i lambda)$ and positive rational widths $s_(i lambda)$. The weights need only short sums of real Gaussians and a scalar inverse square root. If $cal(R)$ is the product of the intervals, then
$
 sum_(x in ZZ^r) abs(ind_(cal(R))(x)-product_i f_i (x_i))<=2^(-(n+8)).
$ <grid-l1>
All indices, centers, widths and arguments needed for the weights on a single axis can be generated in time polynomial in $n$ and the input bit lengths.
]

== A uniform estimate for omitted samples <grid-mass>

For $s>0$ and real $a$, Poisson summation applied to the translated real Gaussian gives
$
 frac(1,s) sum_(j in ZZ) g lr((frac(j-a,s))) =
 sum_(k in ZZ) exp(-pi s^2 k^2)e(-a k).
$
The scalar Fourier integral is also derived in @lat-transforms. The difference from one in absolute value is at most $frac(2q,1-q)$ for $q=exp(-pi s^2)$, by $k^2>=abs(k)$ on the integers. Whenever $K>=8$ and $s>=K/2$ this is at most $4exp(-K)$ since $pi s^2>=K$. In particular the unnormalized mass is at most $2s$ for $s>=4$ by choosing eight in place of $K$. For every positive $s$ it is at most $2(s+4)$ by increasing the width.

Suppose $s>=K/2$, $v$ is real and $I$ is a finite set of integers for which every omitted $j$ satisfies $v^2+((j-a)/s)^2>=K^2$. We claim
$
 abs(g(v)-frac(1,s)sum_(j in I) g(v) g lr((frac(j-a,s))))
 <=8exp(-K)g(v/2).
$ <grid-omission>
Indeed the infinite sum costs at most $4exp(-K)g(v)$ in error. On the omitted set put $u=(j-a)/s$. Then $g(v)g(u)<=exp(-K)g(v/2)g(u/2)$ since $3pi K^2/4>=K$. The mass estimate at width $2s$ bounds the extra error by $4exp(-K)g(v/2)$. The decaying factor on the right of @grid-omission is essential to summation over the ambient lattice.

== One step of refinement <grid-step>

Consider one interval $[a,a+B)$. For positive integers $m$ set
$
 u_m (x)=frac((x-a+1/2)m,B), quad
 G_m (u)=sum_(0<=j<m) g lr((frac(j-u,K))).
$
The coarse center in normalized coordinates is $u=u_m (x)$. The center after doubling is $2u$. Put $W_j=[2j-L,2j+L) inter ZZ$ and write
$
 w_(j s)=frac(1,R) g lr((frac(j-s/2,R))).
$
The identity
$
 lr((frac(j-u,K)))^2 +lr((frac(s-(j+3u)/2,R)))^2 =
 lr((frac(j-s/2,R)))^2+lr((frac(s-2u,K)))^2
$
follows by expansion and $4R^2=3K^2$. When $s$ lies outside $W_j$, the right side is at least $K^2$ since $abs(s-2j)>=L>=2K R$. Apply @grid-omission to the left side at width $R$ with $v=(j-u)/K$. The result is
$
 abs(g lr((frac(j-u,K)))-sum_(s in W_j) w_(j s) g lr((frac(s-2u,K))))
 <=8exp(-K)g lr((frac(j-u,2K))).
$

After summing in $j$ the missing coefficient at sample $s$ of the fine grid is
$
 delta_m (s) = ind_([0,2m))(s) - sum_(0<=j<m,thin s in W_j) w_(j s) .
$ <grid-delta>
This coefficient can be negative. It vanishes outside $[-L,2m+L)$ and has absolute value at most three everywhere by the mass estimate at width $R$. Define the two-band correction
$
 E_m (u)=sum_(s in W_0 union W_m) delta_m (s)g lr((frac(s-2u,K))).
$
For $s$ in $[-L,2m+L)$ outside the two bands, $L<=s<2m-L$. In particular the indicator in @grid-delta is one. Every omitted integer $j$, including those outside $[0,m)$, satisfies $abs(2j-s)>=L$. Apply @grid-omission with $v=0$, center $s/2$ and width $R$ to obtain $abs(delta_m (s))<=8exp(-K)$. Regrouping the finite sums now gives
$
 abs(G_m (u)+E_m (u)-G_(2m)(2u))
 <=8exp(-K)lr((sum_(0<=j<m)g lr((frac(j-u,2K))) +G_(2m)(2u))).
$ <grid-refine>
The correction is *added* to the coarse grid. At levels where the bands overlap, every sample in the intersection is counted once.

== Total error over all integer arguments <grid-total>

For fixed $j$ the samples of $g((j-u_m (x))/K)$ as a function of $x$ form a Gaussian of center $a-1/2+frac(j B,m)$ and width $frac(K B,m)$. Thus
$
 sum_(x in ZZ) G_m (u_m (x))<=2(K B+4m).
$
Applying this bound to the two widths and grid sizes on the right of @grid-refine gives total step error at most $8exp(-K)(6K B+24m)$. Define
$
 f(x)=frac(1,K)lr((G_1 (u_1 (x))+
 sum_(j=0)^(J-1) E_(2^j)(u_(2^j)(x)))) .
$ <grid-form>
By telescoping, $K f$ differs from $G_M (u_M)$ for $M=2^J$ in total absolute error at most $8J exp(-K)(6K B+24M)$.

We have $M>=2K^2 B$, since $K<=2^(8+2n)$ and $17+5n<=J$. Suppose $x$ is in the interval and $j$ is outside $[0,M)$, or conversely. In either case $abs(j-u_M (x))>=M/(2B)>=K^2$ because the endpoints for the integer variable are separated from the real cut by $1/2$. At an interior $x$, @grid-omission with $v=0$ bounds the discrepancy between $G_M (u_M (x))$ and $K$ by $8K exp(-K)$. At an exterior $x$ every term in the grid is bounded by $exp(-K)$ times the term of doubled width. Summing the latter grid over all $x$ gives at most $2(2K B+4M)$ before multiplication by $exp(-K)$. Hence the total discrepancy of the fine grid from $K ind_([a,a+B))$ is at most $exp(-K)(12K B+8M)$. Including the telescoping error and dividing by $K$ proves
$
 sum_(x in ZZ) abs(f(x)-ind_([a,a+B))(x))
 <=256(J+1)(B+2^J)exp(-K)<=2^(-H).
$
For the last inequality use $J+1<=2^J$, $B<=2^J$, $exp(-K)<=2^(-K)$ and $9+2J+H<=K$.

Each $f_i$ consequently has absolute mass at most $B_i+2^(-H)<=2^(n+1)$. Telescope the difference of the products, replacing one factor at a time. The sum of absolute errors is at most
$
 r 2^((n+1)r) 2^(-H)<=2^(-(n+8))
$
since $r<=n$, $r<=2^n$ and $n+(n+1)r+n+8<=H$. This also holds when $r=0$ by the empty product convention. These arguments may first be made over products of finite sets and then over an increasing exhaustion, so there is no unproved interchange for signed infinite sums.

== Enumerating the correction terms <grid-index>

The leading term in @grid-form has weight $1/K$, center $a-1/2$ and width $K B$. At level $j$ take $m=2^j$. The sample $s$ has weight $frac(delta_m (s),K)$, center $a-1/2+frac(s B,2m)$ and width $frac(K B,2m)$. Thus all weights have absolute value at most one. Each coefficient @grid-delta can be computed by considering only
$
 floor(s/2)-L<=j'<=floor(s/2)+L
$
and testing $0<=j'<m$ and $2j'-L<=s<2j'+L$. These inequalities imply the displayed range, including for negative $s$. There are $2L+1$ candidates. Since $R^2=3K^2/4$, each weight in that local sum is the product of $frac(1,sqrt(R^2))$ and $exp(-pi frac((j'-s/2)^2,R^2))$, with rational squared argument.

There are $4L$ raw slots $0<=t<4L$ per level. For $t<2L$ take $s=t-L$. Otherwise take $s=t-3L+2m$ and keep it only if $s>=L$. The second interval begins at $2m-L>=-L$, so precisely its overlap with the first is removed. This works also for touching bands. The same sample at different levels denotes different terms. Together with the leading slot the total is $D=1+4L J$. Every index and coefficient argument has polynomial bit size. Computing $2^j$ does not require a traversal of that many grid points. This proves the theorem.

*Consequence for the phase.* Multiplication by $e(phi(x))$ preserves the pointwise absolute error, with $phi(x)=1/2 x^T A x+v^T x+c$ as in @laurent-phase. Distributing the finite products, we obtain a sum of at most $D^r$ terms each of the form
$
 W sum_(x in ZZ^r) exp lr((-pi sum_i lr((frac(x_i-c_i,s_i)))^2)) e(phi(x)), quad abs(W)<=1 .
$ <grid-complete>
Here the centers $c_i$ and widths $s_i$ come from the chosen slots and $W$ is the product of their signed weights. Each term is absolutely convergent. By @grid-l1, the entire weighted sum differs from the sharp sum by at most $2^(-(n+8))$ in complex modulus. We call a choice of one slot on every axis a tile. A single base-$D$ counter and a test for overlap enumerate the tiles. Storing all $D^r$ choices would defeat the required space bound.

*Lean correspondence.* The one-dimensional estimates run from #raw("GridMass") and #raw("GridTail") through #raw("GridPrecision"). #raw("GridTensor") proves the total error for a unit phase, #raw("GridAtoms") the signed representation, and #raw("QuadraticMixture") the complete-sum estimate #raw("ECDLP.Quadratic.sharp_box"). #raw("RAMAtomSweep"), #raw("RAMBoundary") and #raw("RAMWeights") implement the index and coefficient calculations.
