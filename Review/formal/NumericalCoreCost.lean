import Review.formal.NumericalInverse

/-!
# From the chosen frame and word to the rational weighted block
The integer basis and the word are supplied by the separate selection
routine. This stage includes rational transformation, pivot folding,
binary elimination, change of basis, weights and summation.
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
variable {F : Frame (Fin d)} {B : ℕ}

def packetSlots (d : ℕ) := 2*QPacket.count d+16

def core (P : QPacket (Fin d)) (U : ZMat d) (L : Word d)
    (n : ℕ) (f : Fin d → Atom) (e t b : ℕ) :=
  (pathRun P L).trace.follow (fun y =>
    (readInverse U b).follow (fun V =>
      (basisRun y.2 U V).trace.follow (fun w =>
        blockRun w y.1 n f e t) (packetSlots d))
      (d*d)) (packetSlots d)

def beforeScalar (q : Fee) (t a s : ℕ) := q.before t (5*t) (2*a+1) s

def basisLimit (d a b : ℕ) :=
  basisWord d (Cost.wordBits d a b) (Frame.selectedWordBits d b) (inverseBits d b)

def coreFee (d n e t a b : ℕ) :=
  let q := blockFee d n e t (selectedBits d a b) (radicalBits d a b)
  let z := beforeScalar q (basisTime d) (basisLimit d a b) (packetSlots d)
  let p := z.before (inverseCost d b) (inverseCost d b)
    (inverseCost d b+inverseWidth d b) (d*d)
  beforeScalar p (pathTime d b) (pathWord d a b) (packetSlots d)

theorem core_paid (h : Encoded P (2^a)) (v : P.val.Valid) (g : P.val.Good F)
    (hf : F.Bounded B) (l : Fits B b) (r : f ∈ Fintype.piFinset (fun _ => atoms n))
    (e t : ℕ) :
    let L := F.select B
    let y := P.finish F L
    Bills (core P (F.eval L).pᵀ L n f e t b)
      (block y.2 y.1 (Boundary.multiplier n f) e t) (coreFee d n e t a b) := by
  obtain ⟨pre,_,rad,pkt⟩ := word_size h v g hf l
  obtain ⟨u,w⟩ := selected_limits g.1 g.2.1 hf l
  have m := pre _ (List.prefix_refl _)
  dsimp only [core,coreFee,beforeScalar,basisLimit]
  refine Bills.before (path_ok h v g hf l).paid ?_ (packetSlots d)
  refine Bills.before (inverse_paid g.1 g.2.1 hf l) ?_ (d*d)
  refine Bills.before (basis_ok m u w rfl).paid ?_ (packetSlots d)
  exact block_paid pkt rad r e t

end ECDLP.Numerics.Cost
