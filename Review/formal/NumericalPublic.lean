import Review.formal.NumericalUniform
import Review.formal.TateLaurentGrowth

/-!
# Numerical price on every admissible Laurent table
No loop here is priced by the numerical value of a box length. The
quadratic's matrix is allowed to be singular. Its rational entries
are recovered by a bounded numerator and one common denominator.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Growth
open ECDLP.Tate.Schedule.LaurentReader (Admissible)
open ECDLP.Parameters (dim bits)
open Matrix
variable {ι : Type} {s : Scale ι} {d N m T b : ℕ} {p : Phi m} {lo B : Fin m → ℤ}
variable (D : Reduction)

local notation "readerWork" => Tate.Schedule.LaurentReader.work
local notation "readerLimit" => Tate.Schedule.LaurentReader.limit

def publicBits (N : ℕ) := 3*bits (readerWork N)+1

theorem ready (h : Admissible d N lo B T p) : Ready lo B p (publicBits N) := by
  have v : Fits (readerWork N) (bits (readerWork N)) :=
    (Nat.le_succ _).trans (Parameters.floor _)
  have g := v.down h.period
  have e (x : Tate.Schedule.LaurentReader.Probe.Part (Fin m)) :
      Short (x.rational p) (publicBits N) := by
    obtain ⟨y,s,u⟩ := h.numerator x
    rw [u]
    exact ((Short.integer ((Fits.two.mul g).down s.le)).divide
      (Short.nat g)).up (by unfold publicBits;omega)
  refine ⟨⟨fun i j => e (.pair i j),fun i => e (.axis i),e .origin⟩,?_,?_,
    fun i => (h.box i).2.1,?_⟩
  · intro i
    have l := h.box i
    exact (v.down (show (lo i).natAbs ≤ readerWork N by
      rw [←Int.ofNat_le,Int.natCast_natAbs]; exact l.1)).up (by unfold publicBits;omega)
  · intro i
    have l := h.box i
    exact (v.down (show (B i).natAbs ≤ readerWork N by omega)).up (by unfold publicBits;omega)
  · intro i j
    rw [abs_of_nonneg (h.matrix i j).1]
    exact (h.matrix i j).2.le

def publicPrice (b : ℕ) := uniform D (13*dim b) (publicBits (readerLimit b))

def publicRun (b : ℕ) (lo B : Fin m → ℤ) (p : Phi m) :=
  tableRun D p lo B (publicBits (readerLimit b))

theorem public_paid (h : Admissible (dim b) N lo B T p) (l : N ≤ readerLimit b) :
    Priced (publicRun D b lo B p) (sharp lo B T p) (publicPrice D b) :=
  uniform_paid D h.dim (ready (h.mono l)) T

theorem bit_growth {n : ι → ℕ} (h : Subexp s n) :
    Poly s (fun i => bits (n i)) := by
  obtain ⟨k,p⟩ := h.explicit
  have e := s.clockPoly
  exact (((Bound.lit s.poly k).mul e).add (Bound.lit _ 1)).down
    (fun i => bits_le (p i))

theorem growth_public (s : Scale ι) : Reasonable s (fun i => publicPrice D (s.bits i)) :=
  growth_uniform D (s.digits.scale 13)
    (((Bound.lit _ 3).mul (bit_growth (Tate.Schedule.LaurentReader.Growth.work s))).add
      (Bound.lit _ 1))

end ECDLP.Numerics.Cost
