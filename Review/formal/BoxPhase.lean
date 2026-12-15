import Review.formal.NumericalSharp

/-!
# Unrestricted rational quadratic tables
Reduce each entry modulo two while staying symmetric. The second
real-part evaluation supplies the imaginary part via a quarter turn.
No bounds are imposed on the input numerators or denominators.
-/
namespace ECDLP.BoxSum
set_option autoImplicit false
open Complex Matrix Finset ECDLP.Numerics DLog.Precision
open scoped Real
variable {d : ℕ}


def residue (q : ℚ) : ℚ := q-2*⌊q/2⌋

theorem residue_small (q : ℚ) : |residue q| ≤ 2 := by
  have u := Int.floor_le (q/2)
  have v := Int.lt_floor_add_one (q/2)
  rw [residue,abs_le]
  constructor <;> linarith

def reduce (p : Phi d) : Phi d where
  A := p.A.map residue
  symm := by rw [←transpose_map,p.symm]
  b := p.b
  c := p.c

theorem reduced (p : Phi d) (i j) : |(reduce p).A i j| ≤ 2 :=
  residue_small (p.A i j)

def turns (p : Phi d) (x : Fin d → ℤ) : ℤ :=
  ∑ i, x i * (∑ j, ⌊p.A i j/2⌋ * x j)

theorem difference (p : Phi d) (x : Fin d → ℤ) :
    p.eval (Gauss.Packet.lattice x) = (reduce p).eval (Gauss.Packet.lattice x) + turns p x := by
  simp only [Quadratic.eval,Quadratic.mat,Quadratic.lin,reduce,residue,Gauss.Packet.lattice,
    dotProduct,mulVec,map_apply,turns]
  push_cast
  simp_rw [sub_mul,Finset.sum_sub_distrib,mul_sub,Finset.sum_sub_distrib]
  simp_rw [mul_assoc (2:ℝ),←Finset.mul_sum,mul_left_comm _ (2:ℝ),←Finset.mul_sum]
  ring

theorem reduce_twist (p : Phi d) (x : Fin d → ℤ) :
    (reduce p).twist x = p.twist x := by
  rw [Quadratic.twist,Quadratic.twist,difference p x,ofReal_add,ofReal_intCast,
    mul_add,Complex.exp_add,mul_comm _ (turns p x:ℂ),exp_int_mul_two_pi_mul_I,mul_one]

def shifted (p : Phi d) : Phi d := {p with c:=p.c-1/4}

theorem shifted_twist (p : Phi d) (x : Fin d → ℤ) :
    (shifted p).twist x = p.twist x * -I := by
  have e : (shifted p).eval (Gauss.Packet.lattice x) = p.eval (Gauss.Packet.lattice x) - 1/4 := by
    rw [Quadratic.eval,Quadratic.eval,show (shifted p).mat = p.mat from rfl,
      show (shifted p).lin=p.lin from rfl,show (shifted p).c=p.c-1/4 from rfl]
    push_cast
    ring
  rw [Quadratic.twist,Quadratic.twist,e,ofReal_sub,ofReal_div,ofReal_one]
  push_cast
  rw [show (2*π*I:ℂ) * ((p.eval (Gauss.Packet.lattice x):ℂ)-1/4) =
      2*π*I*(p.eval (Gauss.Packet.lattice x):ℂ) + (-π/2*I) by ring,
    Complex.exp_add,exp_neg_pi_div_two_mul_I]

noncomputable def exactSum (p : Phi d) (lo B : Fin d → ℤ) : ℂ :=
  ∑ x ∈ Poisson.box lo B, p.twist x

theorem exact_real (p : Phi d) (lo B : Fin d → ℤ) :
    exactSum (reduce p) lo B = exactSum p lo B := by
  simp only [exactSum,reduce_twist]

theorem exact_imag (p : Phi d) (lo B : Fin d → ℤ) :
    (exactSum (shifted (reduce p)) lo B).re = (exactSum p lo B).im := by
  simp only [exactSum,shifted_twist,reduce_twist,←Finset.sum_mul]
  rw [mul_neg,neg_re,mul_I_re,neg_neg]

end ECDLP.BoxSum

