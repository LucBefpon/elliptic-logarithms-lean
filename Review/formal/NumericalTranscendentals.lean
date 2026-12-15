import Review.formal.NumericalRadicals

/-!
# Polynomial binary sizes in the rational exponential approximations

Only a Taylor expansion at a bounded real argument is computed.
The split on the size of the Gaussian argument and the reduction to a
fractional part in the phase are both essential to uniformity.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}

def arcBits (m : ℕ) := (6*(2*m+1)+1)*m
def piBits (t : ℕ) := 2*arcBits (2*t+8)+3
def argumentBits (a t : ℕ) := 2*(piBits t+2*a+2)
def chainLength (t : ℕ) := 17*t+34
def expBits (a t : ℕ) := seriesBits (argumentBits a t) (chainLength t)

theorem arc_term (h : Short u 4) (l : k < m) :
    Short ((-1:ℚ)^k*u^(2*k+1)/((2*k+1:ℕ):ℚ)) (6*(2*m+1)) := by
  have p := ((Short.unit.neg.power k).times (h.power (2*k+1))).divide
    (Short.nat (Fits.self (2*k+1)))
  exact p.up (by omega)

theorem arc_size (h : Short u 4) (l : n ≤ m) :
    Short (atanPartial u n) (arcBits m) :=
  Short.sum (Finset.range n) _ (by simpa using l)
    (fun _ j => arc_term h ((Finset.mem_range.mp j).trans_le l))

theorem pi_size (l : n ≤ 2*t+2) : Short (piApprox n) (piBits t) := by
  have p : piTerms n ≤ 2*t+8 := by
    have := piTerms_bounds n
    omega
  have a : Short (1/2) 4 := (Short.unit.divide Short.two).up (by decide)
  have b : Short (1/3) 4 :=
    Short.unit.divide (show Short 3 2 from ⟨by norm_num,by norm_num [Fits]⟩)
  have c : Short 4 2 := ⟨by norm_num,by norm_num [Fits]⟩
  exact (c.times ((arc_size a p).plus (arc_size b p))).up (by unfold piBits;omega)

theorem gauss_arg (h : Short u a) (l : m ≤ t) :
    Joint (-piApprox (Nat.clog 2 m+t)*u,0) (argumentBits a t) := by
  have p : Nat.clog 2 m ≤ t := Nat.clog_le_of_le_pow ((Fits.self t).down l)
  exact (((pi_size (t:=t) (show Nat.clog 2 m+t ≤ _ by omega)).neg.times h).join
    (Short.zero 0)).up (by unfold argumentBits;omega)

theorem circle_arg (h : Short u a) (t : ℕ) :
    Joint (0,2*piApprox (t+1)*Int.fract u) (argumentBits a t) := by
  exact ((Short.zero 0).join
    ((Short.two.times (pi_size (t:=t) (by omega))).times h.fract)).up
    (by unfold argumentBits;omega)

theorem gauss_steps (l : m ≤ t) : terms (4*m) t ≤ chainLength t := by
  unfold terms chainLength
  omega

theorem circle_steps (t : ℕ) : terms 8 t ≤ chainLength t := by
  unfold terms chainLength
  omega

theorem gauss_size (h : Short u a) (t : ℕ) :
    Short (gaussian u t) (expBits a t) := by
  rw [gaussian]
  split
  · next e =>
    have g := Nat.ceil_le.mpr e
    exact (state_envelope (gauss_arg h g) (gauss_steps g)).1.fst
  · exact .zero _

theorem circle_size (h : Short u a) (t : ℕ) :
    Joint (unitRoot u t) (expBits a t) :=
  (state_envelope (circle_arg h t) (circle_steps t)).1

end ECDLP.Numerics.Cost
