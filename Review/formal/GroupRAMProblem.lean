import Review.formal.GroupRAMPoint

/-!
A single family ranging over all valid polynomial-basis presentations,
all smooth long Weierstrass models, and all pairs of rational points.
The argument passed to the program contains no proof fields, group
order, auxiliary factorization, membership bit or answer.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction WeierstrassCurve

structure Problem where
  F : Extension
  W : Affine F.K
  smooth : W.IsElliptic
  P : W.Point
  Q : W.Point

attribute [instance] Problem.smooth

namespace Problem

def bits (i : Problem) := Parameters.bits i.F.q+1
def scale : Scale Problem := Scale.standard bits (fun _ => Nat.succ_pos _)
def input (i : Problem) := Extension.problem i.P i.Q

theorem room (i : Problem) : 2*(i.F.q+1) ≤ 2^i.bits := by
  rw [bits,pow_succ']
  exact Nat.mul_le_mul_left 2 (Parameters.floor _)

theorem degree (i : Problem) : i.F.degree ≤ i.bits :=
  (PolynomialField.exponent_positive i.room).2.1

theorem base (i : Problem) : i.F.p ≤ 2^i.bits :=
  (PolynomialField.exponent_positive i.room).2.2

theorem length : Poly scale (fun i => i.F.degree) := scale.input.down degree

theorem prime_bits : Poly scale (fun i => Parameters.bits i.F.p) :=
  (scale.input.add (Bound.lit _ 1)).down fun i => bits_upper i.base

theorem words (x : ∀ i : Problem, Fin i.F.degree → ZMod i.F.p) :
    Poly scale (fun i => (table (fun j => .n (x i j).val)).size) := by
  have p := prime_bits.add (Bound.lit _ 1)
  exact ((length.mul (p.add (Bound.lit _ 1))).add (Bound.lit _ 2)).down
    (fun i => table_size fun j => Nat.succ_le_succ
      (bits_monotone (ZMod.val_lt (x i j)).le))

theorem value_size (x : ∀ i : Problem, i.F.K) :
    Poly scale (fun i => (Extension.value (x i)).size) := words (fun i => (x i).get)

theorem pair_size {x y : Problem → Data} (p : Poly scale (fun i => (x i).size))
    (q : Poly scale (fun i => (y i).size)) :
    Poly scale (fun i => (Data.pair (x i) (y i)).size) :=
  (p.add q).add (Bound.lit _ 1)

theorem description_size : Poly scale (fun i => i.F.description.size) := by
  have p : Poly scale (fun i => (Data.n i.F.p).size) := prime_bits.add (Bound.lit _ 1)
  have q : Poly scale (fun i => (Data.n i.F.degree).size) :=
    (poly_bits length).add (Bound.lit _ 1)
  exact pair_size p (pair_size q (words (fun i j => i.F.c[j.val])))

theorem point_size (P : ∀ i : Problem, i.W.Point) :
    Poly scale (fun i => (Extension.point (P i)).size) := by
  have p : Poly scale (fun i => (Data.n (Extension.tag (P i))).size) := by
    refine (Bound.lit _ 2).down fun i => ?_
    cases P i <;> simp only [Extension.tag] <;> decide
  exact pair_size p (pair_size (value_size (fun i => Extension.x (P i)))
    (value_size (fun i => Extension.y (P i))))

theorem curve_size : Poly scale (fun i => (Extension.curve i.W).size) :=
  pair_size (value_size (fun i => i.W.a₁)) (pair_size (value_size (fun i => i.W.a₂))
    (pair_size (value_size (fun i => i.W.a₃)) (pair_size (value_size (fun i => i.W.a₄))
      (value_size (fun i => i.W.a₆)))))

theorem input_size : Poly scale (fun i => i.input.size) :=
  pair_size description_size (pair_size curve_size (pair_size (point_size P) (point_size Q)))

def env : Env Problem := ⟨scale,input,input_size⟩

theorem bank : BankE env F :=
  ⟨(Build.arg env).fst.fst,(Build.arg env).fst.snd.fst,length,(Build.arg env).fst.snd.snd⟩

theorem curve : CurveE env (F:=F) W := (Build.arg env).snd.fst

theorem first : PointE env (F:=F) (W:=W) P := (Build.arg env).snd.snd.fst

theorem second : PointE env (F:=F) (W:=W) Q := (Build.arg env).snd.snd.snd

theorem size : NatE env bits := bank.q.bitLength.add (NatE.lit _ 1)

end Problem
end ECDLP.RAM

