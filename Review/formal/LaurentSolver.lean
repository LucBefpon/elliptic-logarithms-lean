import Review.formal.LaurentRadix
import Review.formal.GroupFinal

/-!
# Discrete logarithms from sharp quadratic sums

For a prime field or a polynomial basis of *any* characteristic, the only
remaining mathematical interface is the fixed-absolute-precision real part
of a finite rational quadratic sum. No order, subgroup-membership promise,
factorization, or additional geometric information is passed to either
procedure.
-/
namespace ECDLP.FromBoxes
set_option autoImplicit false
set_option maxRecDepth 4096
open GroupReduction GroupReduction.RadixBox Clear WeierstrassCurve Polynomial
noncomputable section

def pad (q : ℕ) := Parameters.bits q+1

theorem room (q : ℕ) : 2*(q+1) ≤ 2^pad q := by
  rw [pad,pow_succ']
  exact Nat.mul_le_mul_left _ (Parameters.floor _)

variable (o : FourierBox.Oracle) {p : ℕ} [prime : Fact p.Prime]

def solvePrime {W : Affine (ZMod p)} [W.IsElliptic] (P Q : W.Point) :=
  RadixBox.solve p p ZMod.val (Radix.built o
    (BasisLift.prime (b:=pad p) (p:=p) (by have := room p;omega)) p W) P Q

theorem prime_correct (ok : FourierBox.Accurate o)
    {W : Affine (ZMod p)} [W.IsElliptic] (P Q : W.Point) :
    Solved P Q (solvePrime o P Q) :=
  solve_prime (room p) (Radix.exact o _ (Nat.succ_pos _) ok) P Q

variable {f : (ZMod p)[X]} [irr : Fact (Irreducible f)] (h : f.Monic)

include prime in
theorem sizes (f : (ZMod p)[X]) [ir : Fact (Irreducible f)] :
    p ≤ 2^pad (p^f.natDegree) ∧ f.natDegree ≤ pad (p^f.natDegree) := by
  have t : p^f.natDegree ≤ 2^pad (p^f.natDegree) := by have := room (p^f.natDegree);omega
  have v : 2^f.natDegree ≤ p^f.natDegree := Nat.pow_le_pow_left prime.out.two_le _
  exact ⟨(Nat.le_self_pow ir.out.natDegree_pos.ne' _).trans t,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (v.trans t)⟩

def solveExtension {W : Affine (AdjoinRoot f)} [W.IsElliptic] (P Q : W.Point) :=
  RadixBox.solve p (p^f.natDegree) (Miller.constantTerm h)
    (Radix.built o (BasisLift.polynomial h (sizes f).1 (sizes f).2) p W) P Q

theorem extension_correct (ok : FourierBox.Accurate o)
    {W : Affine (AdjoinRoot f)} [W.IsElliptic] (P Q : W.Point) :
    Solved P Q (solveExtension o h P Q) := by
  let : CharP (AdjoinRoot f) p :=
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of f) p prime.out.ne_zero
  exact solve_polynomial_basis h (room (p^f.natDegree)) (Radix.exact o _ (Nat.succ_pos _) ok) P Q

end
end ECDLP.FromBoxes
