import Review.formal.NumericalOutCost
import Review.formal.NumericalTile

/-!
# Uniform cost parameters for sparse Gaussian atoms

The right boundary can be large in value. Its endpoints are described by
their binary digits and every window scan runs only over a short interval.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Matrix Finset
open scoped Matrix
variable {d : ℕ} {p : Phi d} {w₀ x : Vec d} {P : QPacket (Fin d)}
open ECDLP.Poisson Boundary
variable {j : ℕ} {r s lo B : ℤ} {A : Atom}

def windowLength (n : ℕ) := 4*(width n)^2+1
def atomBits (n : ℕ) := levels n + 2*width n+4
def bandCount (n : ℕ) := 1+levels n*(8*(width n)^2)

theorem windowLength_eq (n : ℕ) : windowLength n = 2*(windowSize n).toNat+1 := by
  unfold windowLength windowSize
  have h : 2*(width n:ℤ)^2 = ((2*(width n)^2:ℕ):ℤ) := by push_cast; rfl
  rw [h,Int.toNat_natCast]
  ring

theorem nearby_card (n : ℕ) (m s : ℤ) : (nearby n m s).card ≤ windowLength n := by
  rw [windowLength_eq,nearby_eq]
  exact local_card ..

theorem atom_mem (h : some ⟨j,s⟩ ∈ atoms n) :
    j < levels n ∧ s ∈ band (2^j) (windowSize n) := by
  simpa [atoms] using h

theorem atom_span (h : A ∈ atoms n) :
    Fits (multiplicity A).natAbs (atomBits n) ∧ Fits (sample A).natAbs (atomBits n) := by
  rcases A with _|⟨j,s⟩
  · exact ⟨Fits.one.up (Nat.zero_le _), (Fits.self 0).up (Nat.zero_le _)⟩
  obtain ⟨u,v⟩ := atom_mem h
  have p : Fits (2^j) (levels n) := Nat.pow_le_pow_right (by decide) u.le
  have l := Fits.two.mul ((Fits.self (width n)).pow 2)
  have r := Fits.two.mul p
  constructor
  · rw [Poisson.multiplicity,Int.natAbs_mul,Int.natAbs_pow]
    exact r.up (by unfold atomBits;omega)
  · apply ((r.add l).up (show _ ≤ atomBits n by unfold atomBits;omega)).down
    have e := band_sub _ (show (0:ℤ) ≤ 2^j by positivity) v
    rw [domain,mem_Ico,windowSize] at e
    rw [sample,←Int.ofNat_le,Int.natCast_natAbs,abs_le]
    push_cast
    have g : 0 ≤ (2:ℤ)^j := by positivity
    omega

theorem nearby_fits (h : some ⟨j,s⟩ ∈ atoms n) (l : r ∈ nearby n (2^j) s) :
    Fits r.natAbs (atomBits n) := by
  have e := (atom_mem h).1
  simp only [nearby,mem_filter] at l
  apply (show Fits (2^j) (atomBits n) from Nat.pow_le_pow_right (by decide)
    (by unfold atomBits;omega)).down
  rw [←Int.ofNat_le,Int.natCast_natAbs,abs_of_nonneg l.2.1]
  exact_mod_cast l.2.2.1.le

def inputBits (n a : ℕ) := width n+2*a+3*atomBits n+4

theorem span_size (h : A ∈ atoms n) (l : Fits B.natAbs a) :
    Short (span n B A) (inputBits n a) := by
  have u := (Short.nat (Fits.self (width n))).times (Short.integer l)
  exact (u.divide (Short.integer (atom_span h).1)).up (by unfold inputBits;omega)

theorem center_size (h : A ∈ atoms n) (l : Fits lo.natAbs a) (g : Fits B.natAbs a) :
    Short (center lo B A) (inputBits n a) := by
  have f := (Short.integer l).minus (Short.unit.divide Short.two)
  have u := ((Short.integer (atom_span h).2).times (Short.integer g)).divide
    (Short.integer (atom_span h).1)
  exact (f.plus u).up (by unfold inputBits;omega)

end ECDLP.Numerics.Cost
