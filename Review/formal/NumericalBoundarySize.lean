import Review.formal.NumericalAtomSize

/-!
# Boundary coefficients and their unrounded product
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

def varBits (n : ℕ) := 2*width n+6
def distanceBits (n : ℕ) := 4*atomBits n+2*varBits n+6
def kernelBits (n t : ℕ) :=
  expBits (distanceBits n) (t+2) + (2*varBits n+4*(t+2)+1)
def deltaBits (n t : ℕ) :=
  (kernelBits n (guardBits n+t)+1)*windowLength n+1
def coeffBits (n t : ℕ) := deltaBits n t + (width n+width n)
def weightBits (d n t : ℕ) := coeffBits n (t+2*d)*d

theorem variance_size (n : ℕ) : Short (variance n) (varBits n) := by
  have p : Short 3 2 := ⟨by norm_num,by norm_num [Fits]⟩
  have q : Short 4 2 := ⟨by norm_num,by norm_num [Fits]⟩
  exact ((p.times ((Short.nat (Fits.self (width n))).power 2)).divide q).up
    (by unfold varBits;omega)

theorem distance_size (h : Fits r.natAbs (atomBits n)) (e : Fits s.natAbs (atomBits n)) :
    Short (distance n r s) (distanceBits n) := by
  have u := (Short.integer h).minus ((Short.integer e).divide Short.two)
  exact ((u.power 2).divide (variance_size n)).up (by unfold distanceBits;omega)

theorem kernel_size (h : Fits r.natAbs (atomBits n)) (e : Fits s.natAbs (atomBits n))
    (t : ℕ) : Short (kernel n r s t) (kernelBits n t) :=
  (gauss_size (distance_size h e) (t+2)).times (inverse_size (variance_size n) (t+2))

theorem delta_size (h : some ⟨j,s⟩ ∈ atoms n) (t : ℕ) :
    Short (delta n (2^j) s t) (deltaBits n t) := by
  have u := Short.sum _ _ (nearby_card n (2^j) s)
    (fun r e => kernel_size (nearby_fits h e) (s:=s) (atom_span h).2 (guardBits n+t))
  have e : Short (if 0 ≤ s ∧ s < 2*2^j then 1 else 0) 0 := by
    split
    · exact .unit
    · exact .zero _
  exact (e.minus u).up (by unfold deltaBits;omega)

theorem coefficient_size (h : A ∈ atoms n) (t : ℕ) :
    Short (coefficient n t A) (coeffBits n t) := by
  have e := Short.nat (Fits.self (width n))
  rcases A with _|⟨j,s⟩
  · exact (Short.unit.divide e).up (by unfold coeffBits;omega)
  · exact (delta_size h t).divide e

theorem multiplier_size {f : Fin d → Atom}
    (h : f ∈ Fintype.piFinset (fun _ => atoms n)) (t : ℕ) :
    Short (multiplier n f t) (weightBits d n t) :=
  Short.prod univ _ (by simp) (fun i _ => coefficient_size (Fintype.mem_piFinset.mp h i) _)

end ECDLP.Numerics.Cost
