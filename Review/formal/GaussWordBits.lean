import Review.formal.GaussEncoding

/-!
# Explicit polynomial binary exponents for Fourier words

All numbers in these expressions are ranks or binary exponents, except
N which bounds the number of scalar moves. In particular the growth
bound is multiplied by N, never exponentiated by a number of moves.
-/

namespace ECDLP.Gauss.Quotient
variable {d A B J N D S a b e j u : ℕ}


theorem Fits.one : Fits 1 0 := le_rfl
theorem Fits.one_add (h : Fits A a) : Fits (1+A) (a+1) := by
  rw [Nat.add_comm 1]
  exact h.succ

theorem Fits.log2 (h : Fits A a) : A.log2 ≤ a := by
  by_cases z : A=0
  · simp [z]
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt z,pow_succ,Nat.mul_two]
  exact lt_of_le_of_lt h (Nat.lt_add_of_pos_right (by positivity))

def frameBits (d a : ℕ) := (d+a+1)+(a+((d+1)*2+1)+1)
def detBits (d b : ℕ) := d*d+b*d
def shearBits (d b : ℕ) := d*d+detBits d b
def moveCount (d b : ℕ) := d+3*(detBits d b+1)+d
def growthBits (d u : ℕ) := d+u+1
def centerGrowthBits (d u : ℕ) := 1+((d+1)*2+u)+1
def centerBits (d a u N : ℕ) := centerGrowthBits d u * N + a
def blockBits (d e a b : ℕ) := d+(b+(e+a))+(e+b)+1
def graphBits (d e a u N : ℕ) := detBits d (blockBits d e a (growthBits d u*N))
def wordBits (d b u N : ℕ) := growthBits d u*N+b
def reindexBits (d b u N : ℕ) := cofactorBits d (wordBits d b u N)
def conjugateBits (d b j : ℕ) := b+(d+(d+(j+b)+j))+1
def basisCenterBits (d a b j : ℕ) := d+(b+j+1)+1+a
def finalMatrixBits (d e a b u N : ℕ) := conjugateBits d (graphBits d e a u N) (reindexBits d b u N)
def finalCenterBits (d a b u N : ℕ) := basisCenterBits d (centerBits d a u N)
  (wordBits d b u N) (reindexBits d b u N)

namespace Fits

theorem frame (h : Fits A a) (d : ℕ) : Fits (Packet.cap d A) (frameBits d a) :=
  ((self d).mul h).one_add.mul (h.mul (((self (d+1)).pow 2).mul two)).succ

theorem det (h : Fits B b) (d : ℕ) : Fits (Frame.maxDet d B) (detBits d b) :=
  (factorial d).mul (h.pow d)

theorem shear (h : Fits B b) (d : ℕ) : Fits (Frame.maxShear d B) (shearBits d b) :=
  (factorial d).mul (h.det d)

theorem moves (h : Fits B b) (d : ℕ) : Frame.lengthCap d B ≤ moveCount d b :=
  Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.succ_le_succ (h.det d).log2)) _) _

theorem growth (h : Fits S u) (d : ℕ) : Fits (Frame.growth d S) (growthBits d u) :=
  ((self d).mul h).one_add

theorem centerGrowth (h : Fits S u) (d : ℕ) :
    Fits (Packet.centerGrowth d S) (centerGrowthBits d u) :=
  two.add (((self (d+1)).pow 2).mul h)

theorem center (h : Fits S u) (g : Fits A a) (d N : ℕ) :
    Fits (Packet.centerCap d A S N) (centerBits d a u N) :=
  ((h.centerGrowth d).pow N).mul g

theorem block (h : Fits D e) (g : Fits A a) (f : Fits B b) (d : ℕ) :
    Fits (Packet.blockCap d D A B) (blockBits d e a b) :=
  ((self d).mul (f.mul (h.mul g))).add (h.mul f)

theorem graph (h : Fits D e) (g : Fits A a) (p : Fits S u) (d N : ℕ) :
    Fits (Packet.graphCap d D A S N) (graphBits d e a u N) :=
  (h.block g ((p.growth d).pow N) d).det d

theorem word (f : Fits B b) (p : Fits S u) (d N : ℕ) :
    Fits (Packet.wordCap d B S N) (wordBits d b u N) :=
  ((p.growth d).pow N).mul f

theorem reindex (f : Fits B b) (p : Fits S u) (d N : ℕ) :
    Fits (Packet.reindexCap d B S N) (reindexBits d b u N) :=
  (f.word p d N).cofactor d

theorem conjugate (f : Fits B b) (v : Fits J j) (d : ℕ) :
    Fits (Packet.basisCap d B J) (conjugateBits d b j) :=
  f.add ((self d).mul (((self d).mul (v.mul f)).mul v))

theorem basisCenter (g : Fits A a) (f : Fits B b) (v : Fits J j) (d : ℕ) :
    Fits (Packet.basisCenter d A B J) (basisCenterBits d a b j) :=
  ((self d).mul (f.add v)).one_add.mul g

theorem finalMatrix (h : Fits D e) (g : Fits A a) (f : Fits B b) (p : Fits S u) (d N : ℕ) :
    Fits (Packet.finalMatrix d D A B S N) (finalMatrixBits d e a b u N) :=
  (h.graph g p d N).conjugate (f.reindex p d N) d

theorem finalCenter (g : Fits A a) (f : Fits B b) (p : Fits S u) (d N : ℕ) :
    Fits (Packet.finalCenter d A B S N) (finalCenterBits d a b u N) :=
  (p.center g d N).basisCenter (f.word p d N) (f.reindex p d N) d

end Fits
end ECDLP.Gauss.Quotient
