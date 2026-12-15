import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Bits
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Algebra.Field.ZMod

/-!
# Reader's statement of the elliptic logarithm problem

This file imports only Mathlib. Every field is the standard quotient
by the given monic irreducible polynomial. Its elements are written in
the basis of powers of the residue class of X. The input encodes the
negative lower coefficients of that polynomial, the five coefficients
of a smooth long Weierstrass equation and two arbitrary points.

The tape bears a left marker, then a binary word. Each transition is
one step of Mathlib's single-tape TM0. The interval of cells includes
input, output and all working storage throughout the computation.
-/
namespace EllipticLogarithm
set_option autoImplicit false
open Polynomial WeierstrassCurve Turing

def nat (n : ℕ) : List Bool :=
  false :: (n.bits.flatMap (fun b => [true,b]) ++ [false])

def pair (x y : List Bool) : List Bool := true :: (x ++ y)

variable {p : ℕ} {f : (ZMod p)[X]}

/-- Every residue carries one high marker above its log₂(p)+1 low bits. -/
def block (e : ℕ) (c : ℕ → ZMod p) : List Bool :=
  (List.range e).foldr (fun i tail =>
    pair (nat ((c i).val + 2^(p.log2+1))) tail) (nat 0)

noncomputable def fieldElement (h : f.Monic) (x : AdjoinRoot f) :=
  block f.natDegree (AdjoinRoot.modByMonicHom h x).coeff

noncomputable def point (h : f.Monic) {W : Affine (AdjoinRoot f)} : W.Point → List Bool
  | .zero =>
    let zero := fieldElement h 0
    pair (nat 0) (pair zero zero)
  | .some x y _ => pair (nat 1) (pair (fieldElement h x) (fieldElement h y))

noncomputable def input (h : f.Monic) (W : Affine (AdjoinRoot f)) (P Q : W.Point) :=
  let F := pair (nat p) (pair (nat f.natDegree) (block f.natDegree (fun i => -f.coeff i)))
  let v := fieldElement h
  let E := pair (v W.a₁) (pair (v W.a₂) (pair (v W.a₃) (pair (v W.a₄) (v W.a₆))))
  pair F (pair E (pair (point h P) (point h Q)))

/-- Alphabet letters 0,1,2,3 represent blank, marker, bit zero and bit one. -/
def tape (m : ℕ) (s : List Bool) : List (Fin (m+4)) :=
  ⟨1,by omega⟩ :: s.map (fun b => if b then ⟨3,by omega⟩ else ⟨2,by omega⟩)

/-- One actual run. The auxiliary integer j is the signed head displacement.
At every prefix all cells outside [0,S] must be blank. -/
def run {m n : ℕ} (M : TM0.Machine (Fin (m+4)) (Fin (n+1)))
    (x y : List Bool) (t S : ℕ) : Prop :=
  let readIn := tape m x
  let writeOut := tape m y
  x.length ≤ S ∧ y.length ≤ S ∧ ListBlank.mk writeOut ∈ TM0.eval M readIn ∧
  ∃ (c : ℕ → TM0.Cfg (Fin (m+4)) (Fin (n+1))) (j : ℕ → ℤ),
    c 0 = TM0.init readIn ∧ j 0 = 0 ∧
    (∀ i < t, TM0.step M (c i) = some (c (i+1)) ∧
      j (i+1) = j i + match M (c i).q (c i).Tape.head with
        | some (_,.move .left) => -1
        | some (_,.move .right) => 1
        | _ => 0) ∧
    (∀ i ≤ t, 0 ≤ j i ∧ j i ≤ S ∧
      ∀ z : ℤ, (j i + z < 0 ∨ (S:ℤ) < j i + z) → (c i).Tape.nth z = 0) ∧
    j t = 0 ∧ (c t).Tape = Tape.mk₁ writeOut ∧ TM0.step M (c t) = none

/-- The first number is the least positive order. The second is zero
exactly in the absence case, and otherwise one plus the least logarithm. -/
def answer {G : Type} [AddCommGroup G] (P Q : G) (u v : ℕ) : Prop :=
  (0 < u ∧ u • P = 0 ∧ ∀ a : ℕ, 0 < a → a • P = 0 → u ≤ a) ∧
  (v = 0 ↔ ∀ a : ℕ, a • P ≠ Q) ∧
  (∀ k : ℕ, v = k+1 ↔ k < u ∧ k • P = Q) ∧
  (∀ k : ℕ, v = k+1 → ∀ a : ℕ, a • P = Q → k ≤ a)

/-- One machine and absolute time and space constants for every input.
Both b (field bits) and L (actual input bits) control the same run. -/
def statement : Prop :=
  ∃ (m n : ℕ) (M : TM0.Machine (Fin (m+4)) (Fin (n+1))) (C D : ℕ),
  ∀ (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) (h : f.Monic) [Fact (Irreducible f)]
    (W : Affine (AdjoinRoot f)) [W.IsElliptic] (P Q : W.Point),
  let b := (p^f.natDegree).log2+1
  let x := input h W P Q
  let L := x.length
  b ≤ L ∧ L ≤ 128*b ∧
  ∃ u v t S : ℕ, answer P Q u v ∧ run M x (pair (nat u) (nat v)) t S ∧
    (t:ℝ) ≤ (2:ℝ)^((C:ℝ)*Real.sqrt ((b:ℝ)*Real.log b)) ∧ S+1 ≤ (b+1)^D ∧
    (t:ℝ) ≤ (2:ℝ)^((C:ℝ)*Real.sqrt ((L:ℝ)*Real.log L)) ∧ S+1 ≤ (L+1)^D

end EllipticLogarithm
