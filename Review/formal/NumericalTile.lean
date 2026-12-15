import Review.formal.NumericalFrame

/-!
# Evaluation of the weighted packet and the sparse mixture
The modulus of the output error is uniform in the centers. The one-
dimensional sets passed to the stream are independent of the interval
lengths. Neither Cartesian product is ever materialized.
-/
namespace ECDLP.Numerics
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Poisson DLog.RationalInput DLog.Precision
open Complex Matrix Finset
open scoped Matrix Real

variable {d : ℕ}

def cell (p : Phi d) (w x : Vec d) (a : ℕ → ℚ) (t : ℕ) : ℚ :=
  evaluateFrame (initial p w x) (Quotient.Ambient.cachedFrame w (-p.A))
    (Packet.cap d (control w)) a t

theorem cell_error (p : Phi d) (w x : Vec d) (a : ℕ → ℚ) (t : ℕ)
    (hw : ∀ i, 0 < w i) (small : ∀ i j, |p.A i j| ≤ 2) {A : ℂ}
    (ha : ‖A‖ ≤ 1) (ea : ∀ m, ‖A - (a m:ℂ)‖ ≤ eps m) :
    |(A*(initial p w x).val.theta).re - (cell p w x a t:ℝ)| ≤ eps t := by
  have v : (initial p w x).val.Valid := by
    rw [initial_eq]
    exact p.valid (fun i => by exact_mod_cast hw i) _
  have nz : ∀ i, w i ≠ 0 := fun i => (hw i).ne'
  have sym : (-p.A)ᵀ = -p.A := by rw [transpose_neg,p.symm]
  rw [cell,Quotient.Ambient.cachedFrame_eq]
  exact frame_error_control _ _ _ a t v (Quotient.Ambient.good nz sym (aligned _ _ _))
    (controlled _ _ _ nz small) ha ea

def atoms (n : ℕ) : Finset Atom :=
  insert none (((range (levels n)).sigma (fun i => band (2^i) (Boundary.windowSize n))).image some)

theorem atoms_eq (n : ℕ) : atoms n = nodes n := rfl

def term (p : Phi d) (n : ℕ) (lo B : Fin d → ℤ) (t : ℕ) (z : Fin d → Atom) :=
  cell p (fun i => span n (B i) (z i)) (fun i => center (lo i) (B i) (z i))
    (Boundary.multiplier n z) t

theorem term_error (p : Phi d) (n : ℕ) (lo B : Fin d → ℤ) (t : ℕ) (z : Fin d → Atom)
    (hb : ∀ i, 0 < B i) (small : ∀ i j, |p.A i j| ≤ 2) :
    |(Quadratic.weight n z * (p.tile n lo B z).theta).re - (term p n lo B t z:ℝ)| ≤ eps t := by
  have h := cell_error p (fun i => span n (B i) (z i))
    (fun i => center (lo i) (B i) (z i)) (Boundary.multiplier n z) t
    (fun i => span_pos _ (hb i) _) small (Quadratic.weight_bound n z) (Boundary.multiplier_error _ _)
  rw [initial_eq] at h
  exact h

def tileBits (d n : ℕ) := d * Parameters.bits (1 + levels n * (8*(width n)^2))

def mixture (p : Phi d) (n : ℕ) (lo B : Fin d → ℤ) (t : ℕ) :=
  let k := tileBits d n + t + 1
  Stream.out (fun _ => atoms n) k (term p n lo B k)

theorem mixture_error (p : Phi d) (n : ℕ) (lo B : Fin d → ℤ) (t : ℕ)
    (hb : ∀ i, 0 < B i) (small : ∀ i j, |p.A i j| ≤ 2) :
    |(p.approximation n lo B).re - (mixture p n lo B t:ℝ)| ≤ eps t := by
  have h : (Quadratic.tiles (Fin d) n).card ≤ 2^tileBits d n := by
    exact Stream.pi_size (fun _ => nodes n) (fun i => node_count n)
  rw [Quadratic.approximation,re_sum,mixture,atoms_eq]
  exact Stream.out_error h _ _ (fun z _ => term_error p _ _ _ _ z hb small)

end ECDLP.Numerics
