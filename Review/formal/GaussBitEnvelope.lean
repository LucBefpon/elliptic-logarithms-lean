import Review.formal.GaussBitBounds

/-!
# End-to-end binary heights at each outer reduction call

Input w and M are encoded by rationals with numerator magnitude and
denominator at most 2^b. The exponents below are explicit polynomials
in d and b. This is a stage-by-stage claim, separate from bit work
inside a single call to the lattice reducer.
-/
namespace ECDLP.Gauss.Quotient.Ambient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {d : ℕ}



variable {w : QV d} {M : QMat d} {b k : ℕ}

def denominatorBits (d b : ℕ) := b*((d+d+d*d)*4)
def ambientBits (d b : ℕ) := 2*d+b*4

structure AtCall (d b : ℕ) (t : State n) : Prop where
  den : ∀ i j, (t.G i j).den ≤ 2^(denBits (2*d) (denominatorBits d b))
  num : ∀ i j, |(t.G i j).num| ≤
    ((2^(numBits (2*d) (denominatorBits d b) (ambientBits d b)):ℕ):ℤ)
  pairing : ZLimit t.J (2^(stateBits (2*d) (denominatorBits d b) (ambientBits d b)))
  basis : ZLimit (SVP.basis t.G) (2^(basisBits (2*d) (denominatorBits d b) (ambientBits d b)))

theorem Input.den_fits (h : Input w M (2^b)) (hw : ∀ i, w i ≠ 0) :
    Fits (gramDen w M) (denominatorBits d b) :=
  ((show Fits (2^b) b from le_rfl).pow _).down (h.den_le hw)

theorem input_fits (d b : ℕ) : Fits (2*d*(2^b)^4) (ambientBits d b) :=
  (Fits.self (2*d)).mul ((show Fits (2^b) b from le_rfl).pow 4)

theorem call_heights (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (h : Input w M (2^b))
    {t : State n} (r : Reached (start w M) n t) : AtCall d b t := by
  obtain ⟨sz,j,ba⟩ := r.sizes (regular hw hm) (gramDen_pos w M) (clears w M) (h.bound hw).gram
  rw [rank_eq] at sz j ba
  have hd := h.den_fits hw
  have ha := input_fits d b
  exact ⟨fun i j => (sz i j).1.trans (hd.den _),
    fun i j => (hd.num ha _).int (sz i j).2,
    (hd.state ha _).matrix j,(hd.basis ha _).matrix ba⟩

theorem prepare_height (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (h : Input w M (2^b))
    {t : State (n+2)} (r : Reached (start w M) (n+2) t) :
    ZLimit t.prepare (2^(prepareBits (2*d) (denominatorBits d b) (ambientBits d b))) := by
  have p := r.prepare (regular hw hm) (gramDen_pos w M) (clears w M) (h.bound hw).gram
  rw [rank_eq] at p
  exact ((h.den_fits hw).prepare (input_fits d b) _).matrix p

theorem output_height (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (h : Input w M (2^b))
    {t : State (rank k)} (r : Reached (start w M) (rank k) t) :
    ZLimit (build k t) (2^(outputBits (2*d) (denominatorBits d b) (ambientBits d b))) := by
  have p := r.build (regular hw hm) (gramDen_pos w M) (clears w M) (h.bound hw).gram
  rw [rank_eq d] at p
  exact ((h.den_fits hw).output (input_fits d b) _).matrix p

end ECDLP.Gauss.Quotient.Ambient
