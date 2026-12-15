import Review.formal.NumericalBasisCode

/-!
# A charged unimodular inverse in binary columns
The solver reads the numerators after rational elimination. The
mathematical inverse occurs in the proof of the readout only.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Matrix Finset
open scoped Matrix
variable {d : ℕ} {p : Phi d} {w₀ x : Vec d} {P : QPacket (Fin d)}
open Scalar ECDLP.Poisson
variable {s j b₀ e : ℕ} {f : Fin d → Atom} {R : Radical}

open QPacket
open DLog.FastMatrix (tabulate tabulate_eq)
variable {F : Frame (Fin d)} {B : ℕ}

def inverseWidth (d b : ℕ) := Binary.elimWidth d (Frame.selectedWordBits d b) 0
def inverseCost (d b : ℕ) := Binary.invCap d (inverseWidth d b)+4*d*d+8

def readInverse (U : ZMat d) (b : ℕ) : Run (ZMat d) :=
  let q := Binary.inverse (inverseWidth d b) d (liftQ U)
  let v := tabulate ((Binary.read q.1).map Rat.num)
  let c := q.2 + 4*d*d+8
  ⟨v,c,c,c+inverseWidth d b⟩

theorem inverse_paid (g : F.Isotropic) (p : F.Primitive) (h : F.Bounded B)
    (l : Fits B b) :
    let U := (F.eval (F.select B)).pᵀ
    Paid (readInverse U b) (QPacket.inverse U) (inverseCost d b)
      (inverseCost d b) (inverseCost d b+inverseWidth d b) := by
  let U := (F.eval (F.select B)).pᵀ
  have det : IsUnit U.det := by
    rw [show U = (F.eval (F.select B)).pᵀ from rfl,Frame.eval_eq,Matrix.det_transpose]
    exact (Frame.select_spec g p h).2.2.2.2
  obtain ⟨x,y⟩ := Frame.select_inverse g p h l le_rfl
  have c := Nat.add_le_add_right (Nat.add_le_add_right y (4*d*d)) 8
  refine ⟨?_,c,c,Nat.add_le_add_right c _⟩
  change tabulate ((Binary.read (Binary.inverse (inverseWidth d b) d (liftQ U)).1).map Rat.num) =
    QPacket.inverse U
  rw [QPacket.inverse_eq U det,tabulate_eq,inverseWidth,x]
  ext i j
  simp [liftQ,U]

def inverseBits (d b : ℕ) := reindexBits d b (shearBits d b) (moveCount d b)

theorem selected_limits (g : F.Isotropic) (p : F.Primitive) (h : F.Bounded B)
    (l : Fits B b) :
    let U := (F.eval (F.select B)).pᵀ
    ZLimit U (2^Frame.selectedWordBits d b) ∧ ZLimit (QPacket.inverse U) (2^inverseBits d b) := by
  obtain ⟨hl,sm,_,_,hu⟩ := Frame.select_spec g p h
  obtain ⟨u,v⟩ := Packet.reindex_limits h (hl.trans (l.moves d)) sm hu
  dsimp only
  rw [Frame.eval_eq,QPacket.inverse_eq _ (by rw [det_transpose]; exact hu)]
  exact ⟨u.mono (l.word (l.shear d) _ _),v.mono (l.reindex (l.shear d) _ _)⟩

end ECDLP.Numerics.Cost
