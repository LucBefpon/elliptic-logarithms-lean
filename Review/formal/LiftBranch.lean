import Review.formal.ClearStream
import Review.formal.LiftSize
import Review.formal.TateStreamCoeff

/-!
# One scalar access to the cleared, weighted sum

We may evaluate all the untruncated clearing formulas at a field label
and extract the coefficients only after the final multiplication.
This avoids nested truncated convolution at depth proportional to the
rank. The path input, sign weights and unscaled box sum enter by their
coefficient oracles.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open Polynomial Finset Tate.Inversion

variable {I R K A : Type} [CommRing R] [Field K] {H : ℕ}

theorem Form.eval_degree (p : Form A) (E : A → R[X]) (h : ∀ i, (E i).natDegree ≤ H) :
    (p.eval E).natDegree ≤ p.mass*H := by
  induction p with
  | var a => simpa [eval,mass] using h a
  | lit k => simp [eval,mass]
  | neg p hp => simpa [eval,mass] using hp
  | add p q hp hq =>
    rw [eval,mass,add_mul]
    exact (natDegree_add_le _ _).trans (max_le (hp.trans (Nat.le_add_right ..))
      (hq.trans (Nat.le_add_left ..)))
  | mul p q hp hq =>
    rw [eval,mass,add_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add hp hq)

theorem degree_prod [Fintype I] (f : I → R[X]) (h : ∀ i, (f i).natDegree ≤ H) :
    (∏ i, f i).natDegree ≤ Fintype.card I * H := by
  refine (natDegree_prod_le _ _).trans ?_
  simpa using sum_le_card_nsmul Finset.univ _ _ (fun i _ => h i)

variable [Fintype I] [DecidableEq I] (pick : Tate.Lattice.Picker I)

def scaleBound (m : ℕ) := 2^(20*m+54)

theorem common_degree (E : Key I → R[X]) (h : ∀ a, (E a).natDegree ≤ H) :
    (common pick E).natDegree ≤ scaleBound (Fintype.card I) * H := by
  have u (j : Places I) : ((factor pick j).eval E).natDegree ≤ 2^(2*Model.base I)*H :=
    ((factor pick j).eval_degree E h).trans (Nat.mul_le_mul_right H (factor_size _ _))
  refine (degree_prod _ u).trans ?_
  rw [←mul_assoc]
  refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (places_card I)).trans ?_)
  unfold scaleBound Model.base
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def branchBound (m H power : ℕ) := m*H + power*(scaleBound m*H)+H

def scalar (power H : ℕ) (w : I → ℕ → K) (input : Key I → ℕ → K)
    (box : ℕ → K) (t : K) :=
  (∏ i, atLabel H (w i) t) *
    Stream.run (fun a => atLabel H (input a) t) pick ^ power * atLabel H box t

noncomputable section
variable (power : ℕ) (w : I → Jet K H) (E : Key I → Jet K H) (box : Jet K H)

def sample : K[X] :=
  (∏ i, Jet.rep (w i)) * common pick (Jet.rep ∘ E) ^ power * Jet.rep box

theorem sample_degree :
    (sample pick power w E box).natDegree ≤ branchBound (Fintype.card I) H power :=
  natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
      (degree_prod _ (fun _ => Jet.rep_small _))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (common_degree pick _ fun _ =>
        Jet.rep_small _))))) (Jet.rep_small _))

theorem sample_jet : (Jet.mk (sample pick power w E box) : Jet K H) =
    (∏ i, w i)*common pick E ^ power*box := by
  simp only [sample,map_mul,map_prod,map_pow,common_map,Function.comp_def,Jet.mk_rep]

theorem sample_scalar (t : K) : (sample pick power w E box).eval t =
    scalar pick power H (fun i => Jet.coeff (w i)) (fun i => Jet.coeff (E i))
      (Jet.coeff box) t := by
  simp only [scalar,Stream.run_eq,label_eq,sample,←coe_evalRingHom,map_mul,map_prod,
    map_pow,common_map,Function.comp_def]

variable [Fintype K] [DecidableEq K]

theorem scalar_correct {j : ℕ} (hj : j ≤ H)
    (room : branchBound (Fintype.card I) H power < Fintype.card K-1) :
    Interpolation.recover j (scalar pick power H (fun i => Jet.coeff (w i))
      (fun i => Jet.coeff (E i)) (Jet.coeff box)) =
    Jet.coeff ((∏ i, w i)*common pick E ^ power*box) j := by
  have deg := (sample_degree pick power w E box).trans_lt room
  have small : j < Fintype.card K - 1 := (hj.trans (Nat.le_add_left _ _)).trans_lt room
  rw [←sample_jet pick power w E box,Jet.coeff_mk _ hj,←Interpolation.coeff _ small deg]
  exact congrArg (Interpolation.recover j) (funext fun x => (sample_scalar _ _ _ _ _ x).symm)

end
end ECDLP.Clear
