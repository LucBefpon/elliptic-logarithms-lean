import Review.formal.NumericalWordSize

/-!
# Size of every scalar computed at a point of the truncated lattice sum
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Matrix Finset
open scoped Matrix
variable {d : ℕ} {p : Phi d} {w₀ x : Vec d} {P : QPacket (Fin d)}

open Packet
variable {y : Fin d → ℤ} {s : ℕ}

def vertexBits (d s a : ℕ) := a+radius d s+1

theorem vertex_size (h : QPacket.Encoded P (2^a)) (e : y ∈ Fintype.piFinset (edges P s))
    (i : Fin d) : Fits (y i).natAbs (vertexBits d s a) := by
  have g := (Short.fromSize (h.fst i)).floor
  have f := Fintype.mem_piFinset.mp e i
  simp only [edges,mem_Icc] at f
  apply (g.add (Fits.self (radius d s))).down
  omega

def diffBits (d s a : ℕ) := vertexBits d s a+a+1
def formBits (d s a : ℕ) :=
  let b := diffBits d s a
  dotBits d a b + a + dotBits d b (dotBits d a b) + 4

theorem form_size (h : QPacket.Encoded P (2^a)) (e : y ∈ Fintype.piFinset (edges P s)) :
    Short (P.widthSq y) (formBits d s a) ∧ Short (P.angle y) (formBits d s a) := by
  have o (i : Fin d) : Short (P.offset y i) (diffBits d s a) :=
    (Short.integer (vertex_size h e i)).minus (Short.fromSize (h.fst i))
  have hr (i j : Fin d) : Short ((P.H.map Prod.fst) i j) a :=
    Short.fromSize (h.matrix i j).1
  have hi (i j : Fin d) : Short ((P.H.map Prod.snd) i j) a :=
    Short.fromSize (h.matrix i j).2
  have l := (short_dot (fun i => Short.fromSize (h.snd i)) o).plus (Short.fromSize h.phase)
  exact ⟨(short_dot o (short_mv hr o)).up (by dsimp only [formBits];omega),
    (l.minus ((short_dot o (short_mv hi o)).divide Short.two)).up (by dsimp only [formBits];omega)⟩

def pointBits (d s a t : ℕ) := 3*expBits (formBits d s a) (t+2)+1

theorem approximate_size (h : QPacket.Encoded P (2^a)) (e : y ∈ Fintype.piFinset (edges P s))
    (t : ℕ) : Joint (P.approximate y t) (pointBits d s a t) := by
  obtain ⟨r,i⟩ := form_size h e
  exact (((gauss_size r (t+2)).join (Short.zero 0)).times
    (circle_size i (t+2))).up (by unfold pointBits;omega)

def termBits (d s a b k t : ℕ) := b+k+pointBits d s a t+2

theorem realTerm_size (h : QPacket.Encoded P (2^a)) (e : y ∈ Fintype.piFinset (edges P s))
    (hu : Joint z b) (hv : Joint w k) (t : ℕ) :
    Short (realTerm P z w t y) (termBits d s a b k t) :=
  (hu.times (hv.times (approximate_size h e t))).fst.up (by unfold termBits;omega)

end ECDLP.Numerics.Cost
