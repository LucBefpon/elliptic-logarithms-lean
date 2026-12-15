import Review.formal.GaussStateHeight

/-!
# Turning every outer height cap into a polynomial binary exponent

Fits x b means x ≤ 2^b. An unsigned binary encoding needs at most b+1
bits, with a further sign bit when required. All functions ending in
Bits below use only constants, sums and products of rank and input
binary exponents. They concern storage for individual exact numbers.
-/

namespace ECDLP.Gauss.Quotient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {k m D L : ℕ}

variable {N P A B : ℕ}

variable {a b c : ℕ}

def Fits (x b : ℕ) := x ≤ 2^b

namespace Fits

theorem mul (h : Fits A a) (g : Fits B b) : Fits (A*B) (a+b) := by
  rw [Fits,pow_add]
  exact Nat.mul_le_mul h g

theorem pow (h : Fits A a) (k : ℕ) : Fits (A^k) (a*k) := by
  rw [Fits,pow_mul]
  exact Nat.pow_le_pow_left h _

theorem add (h : Fits A a) (g : Fits B b) : Fits (A+B) (a+b+1) := by
  rw [Fits,pow_succ,Nat.mul_two]
  exact Nat.add_le_add (le_trans h (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    (le_trans g (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

theorem succ (h : Fits A a) : Fits (A+1) (a+1) := h.add (show Fits 1 0 from le_rfl)

theorem down (h : Fits A a) (e : B ≤ A) : Fits B a := le_trans e h

theorem up (h : Fits A a) (e : a ≤ b) : Fits A b :=
  le_trans h (Nat.pow_le_pow_right (by decide) e)

theorem self (n : ℕ) : Fits n n := (Nat.lt_two_pow_self).le

theorem two : Fits 2 1 := le_rfl

theorem factorial (n : ℕ) : Fits n.factorial (n*n) :=
  ((self n).pow n).down (Nat.factorial_le_pow _)

theorem int {z : ℤ} (h : Fits A a) (e : |z| ≤ (A:ℤ)) : |z| ≤ ((2^a:ℕ):ℤ) :=
  e.trans (Nat.cast_le.mpr h)

theorem matrix {U : Columns n k} (h : Fits A a) (e : ZLimit U A) : ZLimit U (2^a) :=
  e.mono h

end Fits

def budgetBits (N b : ℕ) := b+(N+1)
def denBits (N b : ℕ) := budgetBits N b * (N+1)
def creditBits (N b : ℕ) := budgetBits N b * N
def reducedBits (N p : ℕ) := N + (N + (p+1)*2)
def cofactorBits (N a : ℕ) := N*N + (a+1)*N
def partnerBits (N b : ℕ) := cofactorBits N ((1+(b+1))*N)
def arrangedBits (N b : ℕ) :=
  let u := partnerBits N b + 1
  N + (N + (u+b) + u)
def stateBits (N b a : ℕ) := a + arrangedBits N (reducedBits N (creditBits N b)) + 1
def inverseBits (N b a : ℕ) := creditBits N b + cofactorBits N (stateBits N b a)
def basisBits (N b a : ℕ) := inverseBits N b a + reducedBits N (creditBits N b) + 1
def prepareBits (N b a : ℕ) :=
  N + (basisBits N b a + (partnerBits N (reducedBits N (creditBits N b)) + 1))
def outputBits (N b a : ℕ) := inverseBits N b a + ((N+1)*2+1) + 1
def numBits (N b a : ℕ) := denBits N b + stateBits N b a

namespace Fits

theorem budget (h : Fits D b) (N : ℕ) : Fits (Quotient.budget N D) (budgetBits N b) :=
  h.mul (self (N+1))

theorem den (h : Fits D b) (N : ℕ) :
    Fits ((Quotient.budget N D)^(N+1)) (denBits N b) :=
  (h.budget N).pow _

theorem credit (h : Fits D b) (N : ℕ) : Fits (Quotient.credit N D) (creditBits N b) :=
  (h.budget N).pow _

theorem reduced (h : Fits P c) (N : ℕ) : Fits (reducedCap N P) (reducedBits N c) :=
  (self N).mul ((self N).mul (h.succ.pow 2))

theorem cofactor (h : Fits A a) (N : ℕ) : Fits (cofactorCap N A) (cofactorBits N a) :=
  (factorial N).mul (h.succ.pow _)

theorem partner (h : Fits B b) (N : ℕ) : Fits (partnerCap N B) (partnerBits N b) :=
  ((two.mul h.succ).pow N).cofactor N

theorem arranged (h : Fits B b) (N : ℕ) : Fits (arrangedCap N B) (arrangedBits N b) :=
  (self N).mul (((self N).mul ((h.partner N).succ.mul h)).mul (h.partner N).succ)

theorem state (h : Fits D b) (g : Fits A a) (N : ℕ) :
    Fits (stateCap N D A) (stateBits N b a) :=
  g.add (((h.credit N).reduced N).arranged N)

theorem inverse (h : Fits D b) (g : Fits A a) (N : ℕ) :
    Fits (inverseCap N D A) (inverseBits N b a) :=
  (h.credit N).mul ((h.state g N).cofactor N)

theorem basis (h : Fits D b) (g : Fits A a) (N : ℕ) :
    Fits (basisCap N D A) (basisBits N b a) :=
  ((h.inverse g N).mul ((h.credit N).reduced N)).succ

theorem prepare (h : Fits D b) (g : Fits A a) (N : ℕ) :
    Fits (prepareCap N D A) (prepareBits N b a) :=
  (self N).mul ((h.basis g N).mul (((h.credit N).reduced N).partner N).succ)

theorem output (h : Fits D b) (g : Fits A a) (N : ℕ) :
    Fits (outputCap N D A) (outputBits N b a) :=
  ((h.inverse g N).mul (((self (N+1)).pow 2).mul two)).succ

theorem num (h : Fits D b) (g : Fits A a) (N : ℕ) :
    Fits ((Quotient.budget N D)^(N+1)*stateCap N D A) (numBits N b a) :=
  (h.den N).mul (h.state g N)

end Fits

end ECDLP.Gauss.Quotient
