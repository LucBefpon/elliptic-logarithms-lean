#import "common.typ": *
#let bits = math.op("bits")
#let cl = math.op("clk")
#let fee = math.op("fee")

= From bounded arithmetic to one transition table <mach>

This section assembles the costs and specifies the model. There are two potential pitfalls. Loop lengths can be very large compared to the memory bound, and a proof that the state at each iteration is small does not restrict the work needed to compute the next state. We therefore give programs both for generating the successive tasks and for executing them. We then account for binary data motion and for the entire control flow.

== Two schedules <mach-schedules>

Use an extent $U>=2$, an axis bound $a_0>=1$ and an integer $h_0>=1$ such that
$
  a_0<=U, quad h_0<=U^2, quad U^(a_0)<=2^(2h_0).
$ <mach-sweep>
The two bounds we keep on a calculation are $2^(O(h_0))$ instructions and $U^(O(1))$ live bits. Every implied constant is independent of the instance, including the dimension. For the elliptic problem choose
$
 (U,a_0,h_0)=(b+1,d,w).
$
For the independent sharp-sum theorem of @num choose
$
 (U,a_0,h_0)=(L,r+1,(r+1)bits(L)).
$
The sizing inequalities in @grp-input verify the first choice. For the second, $r+1<=L$, $bits(L)<=L$ and $L<2^(bits(L))$. Also $2^(bits(L))<=2L<=L^2$, so the resulting time bound is $L^(O(r+1))$. In particular the same proof must keep the workspace exponent independent of $r$, even for a very large requested absolute precision.

The bounds are stable under any fixed number of sums, products and compositions whose intermediate sizes obey the same schedule. To see the qualification about sizes, consider calling a procedure once per point in a Cartesian product with dimension $j<=c a_0$ and at most $U^k$ choices per coordinate. There are at most $2^(2c k h_0)$ calls. A counter through them has polynomial bit length by @mach-sweep. One may retain a polynomial-sized array or a bounded accumulator, regenerating an entry by further scans as needed. Retaining *all* outputs requires a separate size estimate. In particular a scan over all tuples of $2^w$ choices on each of $d$ axes is not justified by @mach-sweep.

== The intermediate programs <mach-tree>

A data word is a finite ordered binary tree. Its leaves are naturals, with size $1+bits(x)$ for the leaf $x$. Each pair contributes one in addition to its children. The syntax of a program has the following constructors.

- Fixed natural literals, the argument, first or second projection and a pair-tag test.
- An operation on the two natural children of a pair. The list is addition, truncated subtraction, multiplication, quotient, remainder, integer square root, integer base-two logarithm, greatest common divisor and the comparisons $<$, $<=$, $=$. Unary operations ignore the second input.
- Composition, pairing on the same argument, and a branch with a program for the Boolean test and a program for each alternative.
- A counted loop with a count program, a seed program and an update program.

Use zero for a missing projection or numerical value. Division by zero returns zero, the remainder in that case is the dividend and the integer logarithm of zero is zero. A true test has nonzero numerical value. The loop runs the count and seed on $x$ to obtain $n$ and $u_0$, then runs the *same* update on $(x,(i,u_i))$ for $0<=i<n$ to produce $u_(i+1)$. No function of the input instance can occur as an additional instruction. The count is a computed integer, even when its mathematical analysis uses a bound involving the unknown solution.

For a run let $T$ be its instruction count and $M$ its allowance for live tree size. An atom has cost $(1,1+|x|+|y|)$ on argument $x$ with output $y$, where the bars denote tree size. Composition adds the two counts and one, and likewise adds the two size allowances and one. Pairing uses the same rule with one extra $|x|$ in the size allowance. A branch uses the composition rule for the test and selected alternative. In the loop first combine the seed with all successive updates, adding the counts plus one at each join and taking the *maximum* of the size allowances. Then combine the count program with this run by the composition rule. Every subrun has input and output size bounded by its allowance, by induction. These are upper allowances for accounting. The physical simulation below recycles loop storage.

#lemma[Uniform assembly][
With either schedule, the following operations preserve the program bounds.
1. Substitution of computed values, retaining a fixed number of previously computed data, and branching on computed tests.
2. Iterating a single uniformly bounded update at most $2^(O(h_0))$ times, provided the count and seed have bounded programs and the accumulator has polynomial size.
3. Materializing a table of polynomial length and polynomial-size entries, given bounded programs for its length and for an entry at any valid index. A read at a computed valid index can use a linear scan. For larger tables, a bounded loop may recompute entries, provided it generates each index within the same bounds, keeps a polynomial-size accumulator and makes at most $2^(O(h_0))$ calls to a uniformly bounded entry program.
]

#proof[
Each bound has the form $f(i)<=B(i)^k$ with one integer $k$ for the entire family of instances $i$, and with $B=2^(h_0)$ or $B=U$. Since each base is at least two, sums and products have the same form. Moreover $U<=2^(2h_0)$ so polynomial costs fit the time schedule. Composition, pairing and branching give the first assertion. In the second, the count of instructions is bounded by the setup cost plus the loop count times a uniform upper bound for the update count plus one per update and one for the loop. The size allowance takes the maximum over updates, plus setup. On the $i$th update the original tree, $i$ and $u_i$ fit the assumed polynomial size. For tabulation compute the length first and use it as the count in the second assertion, with an accumulator containing the part already formed. Generate entries in reverse order to prepend them. A read drops the required number of list heads and takes the next one. For recomputation use a bounded program for the count and seed. Apply the second assertion with the index, entry and accumulator programs composed inside the loop. Discard the transient answer after updating the accumulator. The cost of generating the indices is thus included, even for adaptive reads.
]

The uniformity in this lemma is essential. An analysis can be indexed by mathematical objects that the algorithm does not know, including exact real limits, a choice of chart, previous results on a prefix, or the logarithm itself. The program assertion has the form
$
 exists c forall i, quad
 "out"(c,x_i)=y_i, quad
 T(c,x_i)<=2^(A h_(0,i)), quad M(c,x_i)<=U_i^B
$
with $c,A,B$ fixed before $i$. Restricting to a subfamily discards obligations. To join two subfamilies by cases, one must also supply a program computing the branch bit from $x_i$. To pass a new item into a subprogram, the caller must construct the extended tree. An equality of two specifications can transfer a program without changing it. These are the rules behind the predicates #raw("RAM.Build") and its typed variants in the formal development.

== Applying the schedules <mach-account>

Here we spell out which data fit these rules. We include the multiplication of the different time charges because a polynomial-space conclusion does not follow from the time exponent alone.

*Arithmetic.* Signed integers and reduced rationals have the encodings of @num. Compute the two signs, cross products and signs of differences by natural operations. Divide out the greatest common divisor in a rational operation, setting an inverse of zero to zero at a totalized operation. Each exact rational operation on polynomial-bit inputs uses only polynomial-bit transient products. Bounds for the *reduced results* over a long trajectory are needed separately. The same observation applies to Gaussian rationals. Vector and matrix traversals use counted loops. Their dimensions are either read from the header ($r$ for a numerical request, $e$ for field coordinates) or computed by the calling program. The coefficient lists used in recursive enumeration and the lists of elementary moves carry explicit current lengths. Prepending increments the length and projection reads it from the pair. A scan to a terminator is available when a bound is supplied, by freezing its accumulator after the first terminator. These operations do not require an unbounded list-length instruction. A fixed table of formulas in the mathematical construction means arithmetic programs for the entries with their indices as input.

*Group operations and searches.* The curves, point coordinates and all polynomial coefficient vectors have the sizes given in @grp-field. The common-annihilator computation handles one small prime and one current quotient algebra at a time. Its dense operations have polynomial-size inputs. Prime powers in the projections divide an integer of $O(b)$ bits. All scalar chains, the linear digit tests and the verification of an answer use a polynomial number of such field and point records. The tests for small signed collisions, the primary decompositions and the prefix searches have the bounds proved in @grp-field. The two readers receive at most $d$ radix coordinates, with the known curve, base and any translated point encoded explicitly. Their agreement is required only on the specified cases. Their programs have a bound on every input that reaches a call, even if the target is outside the subgroup.

*Transfer and coefficient recovery.* The marker tree has a bounded number of choices per vertex. Its active descriptions have polynomial length. The short-vector pool is indexed by a ternary word of length $O(d)$, and the clearing exponents, degree bounds and prime search cutoffs in @clear and @recover are $2^(O(w))$ by value. Indices into them have $O(w)$ bits. The very large integral lift and the Chinese remainder modulus are objects of the proof. The calculations keep residues, individual cofactors reduced modulo short moduli, the rounded quotient data and one target-field accumulator. The interpolation and inverse-jet formulas in @geo-access are fixed nests of scans over one field at a time. Their number of levels is independent of $b$. A ring of jets of length $H+1$ need never be stored. Computing the short-vector factors uses the fixed-height coefficient operations of @geo-price or the explicit products there. The polynomial splitting over sign choices uses one choice at a time. Combining the scans multiplies a fixed number of factors $2^(O(w))$. The expansions in @laurent use $O(d)$ variables and polynomial-bit tables. The inverse Fourier transform loops over *one* frequency coordinate and one label. There is no product of a separate frequency range for each coordinate.

*Sharp sums.* For the independent problem the estimates of @num-bound are exactly the second schedule. For the histogram calls $r<=13d$, and all the data defining one sum have polynomial length in $b$. The values $n$, the precision arguments and the lengths of all materialized tables are polynomial in $b$. All coordinate loops in @grid-index and the final Cartesian sum have at most $(b+1)^(O(1))$ choices per axis and $O(d)$ axes. The lattice procedure uses dimension at most $2r$ for the rank-$2r$ form and costs $(r+1)^(O(r))$ times a polynomial. Both costs fit the first schedule by @mach-sweep. The exact bit bounds of @lat-reduction apply to the reduced matrix entries, centers, phase data and transformation factors. The short accumulators in @num prevent repeated rational additions from building a denominator with a factor for every summand. Index conversion, computation of the summation limits, matrix reduction, branch bits and each numerical approximation are included. The product of a fixed number of these time bounds again has exponent $O(w)$. Live tables, loop variables, rational arithmetic and the reused workspace of the current subcall are polynomial in $b$. This proves both intermediate program bounds.

== A stack realization with local bit operations <mach-stacks>

#lemma[Binary simulation][
Fix a finite program of @mach-tree. There is a deterministic finite control with a fixed number of stacks, over an alphabet of $32$ symbols, which maps its binary input to its binary output. It uses $O((T+1)(M+1)^3)$ elementary transitions and $O((M+1)^3)$ stack cells. The constants may depend on the program. All stack bottoms, including the inactive ones, are counted.
]

#proof[
An elementary transition jumps, inspects one head (possibly empty), pushes one letter or removes a head. A digit is the five-bit column with all bits equal to that digit. Use a stack with the next unread digit on top. Interchange names by changing finite control. A copy moves an input to temporary storage, then reverses the move to rebuild the original and fill its copy. Each copy, reversal, concatenation and erasure takes linear time and linear additional space in the strings involved. To split off one tree, start a unary counter at one for the number of pending roots. A pair tag increases it by one. A leaf reads its marked digits through the terminator, then decreases it by one. The counter first vanishes at the end of the tree, by induction on the tree and its two subtrees. Transfer back the reversed string collected during the scan. These operations require only a fixed number of extra stacks. A literal has fixed size, and its length is also charged to its output. Projections and the pair test use the same parser.

For arithmetic strip off the markers. Let $k$ be the sum of the significant lengths of the two operands. A row of five bits stores one column of five parallel binary registers. The register width is at most $2k+6$. Produce the widths by counting the operand lengths on auxiliary stacks and lay out zeros and digits by sequential transfers. A sweep reads consecutive register columns, carrying a flag. It emits the updated columns in reverse order on an empty stack. A return pass restores their order. Addition uses the low bit and high bit of the sum of two bits and a carry. Subtraction emits the difference modulo two and carries the borrow, setting the natural result to zero on final underflow by a selection pass. Shifting in a bit, testing for a nonzero digit, and selecting one of two registers by a saved comparison bit are similar one-bit operations. Equality tests the modular difference for zero. Both operands fit a register, so this is exact. Ordering uses the final borrow. The invariant of an addition pass through $j$ columns is that the low $j$ output bits plus $2^j$ times the carry equal the two input residues added with the initial carry. Subtraction satisfies the same identity with the borrow subtracted. This proves the sweep rules including the flags.

To specify the arithmetic loops in detail, use most significant digits first for an input being scanned, with high zeros added as needed.

- Multiplication by $x$ sends a partial product $a$ to $2a+u x$ on the next multiplier bit $u$, hence maintains the product with the scanned prefix.
- For division by $y>0$, a new dividend bit $u$ gives trial remainder $v=2s+u$ from the previous remainder $s$. The quotient bit is one just when $v>=y$, in which case subtract $y$ from $v$. Since $s<y$, the new remainder lies in $[0,y)$. The prefix equals the updated quotient times $y$ plus this remainder. The zero-divisor test selects the stipulated outputs.
- In the square-root routine, maintain the scanned prefix, its integer square root $a$ and $a^2$. After the next base-four digit, the candidate roots are $2a$ and $2a+1$. Indeed the new prefix lies between $4a^2$ and $4(a+1)^2-1$. Compare with $4a^2+4a+1$ to select the new square and root.
- For the base-two logarithm count the input bits strictly following the first one. Increment just when the prefix *before* the current bit is nonzero. The all-zero input gives zero.
- For the greatest common divisor use $2k+2$ Euclidean rounds on the operands, keeping the pair unchanged after the second member vanishes. Each round uses $k+2$ digit steps for its remainder and a final update. With second member $y>0$, the next second member is $s=x mod y$. Either $s<=y/2$ or the following remainder $y-s$ is smaller than $y/2$. This proves termination within the allowance and the Euclidean identity proves correctness.

These updates use at most five registers. For example the root step doubles the old square twice, computes $4a+1$ in a fourth register, adds the two to obtain the trial square and uses the fifth for the disposable subtraction. Its borrow selects the square and the bit to shift into the root. For the Euclidean update the current dividend can be consumed one bit at a time and only the remainder is required. The operands are below $2^k$ and the prefix, product and trial-square bounds above fit $2k+6$ bits. A Euclidean remainder step needs only $k+2$ bits, since its unreduced remainder is below $2^(k+1)$ and the inputs never increase beyond the original maximum. The clock for the rounds can itself be made by copying a unary block an appropriate number of times. Its length is at most $(k+3)(2k+2)$ elementary selectors. Each selector takes a bounded number of sweeps. Thus even including clock formation, loading, extraction and stripping high zeros the time is $O((k+1)^3)$ with at most as many extra cells.

It remains to compose these routines. By induction on program syntax we have a stack fragment acting on the top tree with an arbitrary untouched suffix of stacks. Composition uses two fragments in sequence. Pairing retains a copy of the argument and the first output while needed. A branch computes the test on a copy, disposes of the test result and jumps to the selected fragment. The loop keeps the remaining count, current index, original input and accumulator on four stacks. When the remaining count is nonzero, decrement it and form the next index, retaining the old index for the update. Assemble the triple with copies as needed, run the update and replace the old accumulator. The new layout after each iteration has exactly the same roles, with no retained history. At zero dispose of the count, index and saved input. Every live argument and result has size at most $M$, the indices fit the initial count, and the auxiliary costs at a syntax node are bounded by a constant times $(M+1)^3$ per invocation or iteration. The time bound now follows by addition over $T$. For space use the maximum over iterations at a loop and addition of saved values along a path in the *fixed syntax tree*. In particular the number of simultaneously live auxiliary stacks has an input-independent upper bound.

To realize the fragments by finite control, take a fixed supply of $k_0$ stack names sufficient for that bound. Use a list of distinct active names in the control. When creating an empty stack choose the first unused name. Release a stack only after it is empty. Operations under a saved stack leave its name reserved. Composition connects the exit of one finite graph to the next entry. A head test has $33$ possibilities. Connect the exit of the repeat body to its head test. The loop layout invariant just proved permits reusing this graph and the same pool of stack names. The directory contributes only finitely many states. An inactive stack is empty by induction, so the total number of physical cells equals the sum of occupied lengths plus $k_0$. At the exit just the answer stack is active. Its name is known to the final control state. This proves the lemma.
]

For comparison with the formal estimates, put
$
 fee(k)&=16384(k+1)^3, \
 B&=8 fee(2M+2)+8192(M+1), quad m_0=F B ,
$
where $F$ is the number of nodes of the original program syntax, counting all branch and loop children once. The formal stack bounds before reversing the input and output are $T B$ transitions and $m_0$ units of active stack mass, counting the active bottoms. In the arithmetic part the initialization is charged $1024(k+1)^2$, the control at most $200(2k+8)$ per selector plus three, and extraction at most $30(2k+6)+48$. Even with two further joins this fits $fee(k)$ by expansion. The size of any transient stack excursion of bounded duration is controlled by its initial mass plus that duration, since a push or stack creation adds at most one. Applying this observation to the *local* operations, and the preceding induction to loops, yields a workspace estimate independent of $T$. Including two reversals to accommodate the orientation of the physical tape, the formal estimates for the input and output in the order of @wire-grammar are
$
 n=T B+12m_0+2, quad N=7m_0+k_0
$
for transition count and total physical cells respectively.


== One tape and an exact clock <mach-tape>

#lemma[Single-tape simulation][
A finite control with $k_0$ stacks as above, time bound $n$ and cell bound $N$ can be simulated on a single tape with head confined to the integer interval $[0,N+1]$. It suffices to use
$
 n(2N+6)+3N+5
$
transitions. The input, workspace and output all lie in the indicated interval. At halt the head is at zero, the output begins there with the boundary symbol and the rest of the tape is blank.
]

#proof[
Use a tape letter consisting of a boundary bit and $k_0$ tracks, each with $32$ possible stack letters and an additional vacant value. The blank has bit zero and all tracks vacant. At cell zero put the same letter with bit one. At cell $i+1$ of each track put the symbol $i$ places above its stack bottom, starting with $i=0$. All unoccupied entries are vacant. At every control boundary the head is at zero. Reversing the initial and final stacks in the preceding simulation accounts for this physical convention.

A control jump writes the unchanged symbol. Otherwise move right to the first vacancy on the selected track. If the operation is a push, write the symbol there. For an inspection or pop, step back one cell. Read the track symbol there, obtaining a vacancy at the boundary for an empty stack. Preserve the letter on inspection. Erase that track entry alone on a pop. In either case update the finite control and return left to the marker. The operations preserve the invariant by direct inspection of the first vacancy. A stack has length at most $N$, so at most $N+1$ cells to the right are traversed, with at most that many return moves and at most four additional transitions, including changes of phase. This proves the bound $2N+6$.

When the stack control halts, the output is alone on the stack indicated by the final state. Starting to the right of the marker, copy each letter of this stack to the original input track and clear the remaining tracks in that cell by one write, then advance. This also works if the two track names coincide. At the first vacant entry return to the marker and enter a state with no transition. The last phase takes at most $3N+5$ transitions. No entry beyond the visited cells was ever changed. The table can be taken to have eight phases per stack state and alphabet of size $2 dot 33^(k_0)$. Each nonhalting entry changes state and either writes one letter or moves by one cell. There is no instruction that tests an absolute head position.
]

Number the finite states with the initial one zero. Number the letters with blank zero, boundary one and the two bit letters two and three. The four letters are distinct because the input track exists and the two replicated bits differ. The machine becomes a rectangular table with an entry for each state and letter, where a missing instruction denotes a halt. A halting deterministic run in this model has a *unique* number $t$ of successful transitions up to the first missing entry. Including an extra charged test for this entry would change time by one.

In a relative-tape semantics the final tape alone would not certify its absolute position. For each prefix, add to the configuration the signed sum of the left and right displacements, starting at zero. At displacement $j$, relative offset $i$ represents cell $j+i$. This invariant holds initially and survives each move and write. By the simulation, at every prefix the displacement is in $[0,S]$ with $S=N+1$, and whenever $j+i$ lies outside the interval the relative symbol is blank. At the end the displacement is zero. Forgetting the displacement recovers ordinary single-tape iteration exactly. Conversely, with displacement given, the $S+1$ absolute symbols, state and head determine the entire relative tape since all other cells are blank. One explicit Boolean encoding uses one bit per cell and possible triple of symbol, head flag and state, setting exactly one of these bits per cell. It takes
$
 (S+1) 2 abs(Gamma) abs(Lambda)
$
bits for alphabet $Gamma$ and states $Lambda$. This justifies a space bound in bits, including finite control and all temporary work even if later erased. It imposes no cost convention on access to this array.

Equivalently store a bounded vector with head index and state, reject any move out of range and follow the rectangular table one step at a time. The absolute-symbol invariant proves by induction that this interpreter succeeds for the same $t$ steps on any interval containing $[0,S]$. At the last step the missing next entry can be tested directly. If using an a priori larger time bound, let the interpreter repeat the final configuration when it sees the halt entry. The configuration at the larger time is exactly the halted one. This removes any need to know the actual stopping time or the space used by an instance before starting. The interpreter observation is separate from the time charge on the single-tape machine itself.

== Conclusion of the elliptic theorem <mach-end>

The program for the elliptic problem is fixed by the constructions of @grp-field through @num. On each admissible box the cleared identity, the outer interpolations and signed reconstruction give $W(cal(E))^(A_0)$ times the marker sum, by @clear-target. This factor is nonzero, which gives the test in @grp-agreement. The positive shift and Fourier rounding implement each auxiliary evaluation. The marker has the support of the required solution set and a nonzero weight on that set. Combining the order search and the logarithm search with the primary computations therefore gives the answer of @wire. A failed group check cannot discard a valid result under the input promises. The bounds at @mach-account include every computation that leads to such a check.

The simulations preserve both schedules. In the elliptic case the added polynomial factors fit $2^(O(w))$ since $b+1<=2^(2w)$. Write
$
 W(u)=floor(sqrt(u bits(u)))+1 .
$
As $w=W(b_0+1)<=2W(b_0)$ and powers of $b+1=b_0+2$ are bounded by fixed powers of $b_0+1$, there are absolute integers $C,D$ such that
$
 t<=2^(C W(b_0)), quad S+1<=(b_0+1)^D .
$ <mach-final>
The finite choices of state encoding and the constants precede the choice of field and record. The polynomial space claim holds with just a further constant increase in $D$ when charging the Boolean configuration above. The fixed-width and header variants inherit the same rates with their own constants by @wire-width. The same argument with the second schedule proves the machine claim in @num.

For clarity, $W(u)<=4sqrt(u ln u)$ for $u>=2$ by @grp-input. Thus
$
 t<=2^(4C sqrt(b_0 ln b_0)).
$
For $q>=16$ use $b_0<=4 ln q$ and $ln b_0<=3ln ln q$ to obtain
$
 t<=exp(16C sqrt(ln q dot ln ln q)).
$
One can also express subexponential growth entirely with integers. For any $k in NN$ and $b_0>=2^(16(k C)^2+2)$ one has $t^k<=2^(b_0)$. Indeed put $j=floor(log_2 b_0)$ so $j>=16(k C)^2+2$. Since $j^2<=2 dot 2^j$ (check $j<=3$ and use $(j+1)^2<=2j^2$ thereafter),
$
 4(k C)^2 (j+1)<=j^2/2<=b_0 .
$
Consequently $(k C W(b_0))^2<=4(k C)^2 b_0(j+1)<=b_0^2$. Raising the time bound to the $k$th power proves the assertion.

*Lean correspondence.* The first-order language is #raw("RAMMachine") with assembly rules in #raw("RAMBuild") and #raw("RAMFold"). The programs in #raw("GroupRAMComplete") and #raw("BoxExecution") each take a bounded rational reduction program as a hypothesis. The theorem #raw("RAM.reductionE") in #raw("GaussRAMReduction") discharges it in #raw("Uniform") and #raw("BoxMachine"). The files leading to #raw("GroupBitRAM") prove the arithmetic sweep laws. #raw("BitCorrect"), #raw("BitFinite"), #raw("BitOrientation") and #raw("PostBuild") implement the successive compilations. #raw("PostSupport"), #raw("PostClock") and #raw("PostBits") account for the actual steps and all intermediate configurations. #raw("EndToEnd") proves the field theorem, #raw("PostOrdinal") the numbered-table version and #raw("GroupWire") the promise statement on lists of natural numbers. #raw("PublicClock") supplies the variant with a predetermined upper clock and interval. In the formalism the transition function is a Mathlib #raw("Turing.TM0.Machine") and the final tape has the usual semantics modulo trailing blanks. The boundary and digit letters are nonblank, so this convention cannot identify two different answers.
