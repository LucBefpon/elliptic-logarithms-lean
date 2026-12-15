import Review.formal.NumericalCommon
import Review.formal.NumericalGrowthBlock

/-!
# Joining reduction, word selection and weighted packet evaluation
The gain is computed from the exact denominator product. A price needs
to be independent of the chosen atom, so we take a finite upper bound
over all possible gains for the same input size.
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

variable (D : Reduction)

def routeSlots (d h : ℕ) :=
  3*d*d + moveCount d h*(d*d+4) + 16

def dispatch (w : Vec d) (M : SymInput d) (A C : ℕ) (P : QPacket (Fin d))
    (n : ℕ) (f : Fin d → Atom) (t a : ℕ) :=
  let h := frameLimit d a
  let B := Packet.cap d A
  let e := d*Parameters.bits C
  (D.run w M B (a+a) h).follow (fun y =>
    core P y.basis y.word n f e t h) (routeSlots d h)

def everyGain (d n t a : ℕ) :=
  Fee.upper (gainLimit d (initBits d a))
    (fun e => coreFee d n e t (initBits d a) (frameLimit d a))

def dispatchFee (d n t a : ℕ) :=
  let h := frameLimit d a
  let price := D.price d (a+a) h
  (everyGain d n t a).before price.time price.space price.word (routeSlots d h)

theorem dispatch_paid (hp : InRange p a) (hw : ∀ i, Short (w₀ i) a)
    (hx : ∀ i, Short (x i) a) (pos : ∀ i, 0 < w₀ i)
    (small : ∀ i j, |p.A i j| ≤ 2)
    (r : f ∈ Fintype.piFinset (fun _ => atoms n)) (t : ℕ) :
    let P := initial p w₀ x
    Bills (dispatch D w₀ (-p.A) (control w₀) P.common P n f t a)
      (cell p w₀ x (Boundary.multiplier n f) t) (dispatchFee D d n t a) := by
  have nz : ∀ i, w₀ i ≠ 0 := fun i => (pos i).ne'
  have sym : (-p.A)ᵀ = -p.A := by rw [transpose_neg,p.symm]
  have g : (initial p w₀ x).val.Good (tileFrame p w₀) := by
    rw [tileFrame,Ambient.cachedFrame_eq]
    exact Ambient.good nz sym (aligned _ _ _)
  have v : (initial p w₀ x).val.Valid := by
    rw [initial_eq]
    exact p.valid (fun i => by exact_mod_cast pos i) _
  have e := initial_size hp hw hx
  have l := (control_size hw).frame d
  have h := Packet.bounded_frame v g (controlled _ _ _ nz small)
  rw [Fintype.card_fin] at h
  have a₀ : Ambient.Input w₀ (-p.A) (2^(a+a)) :=
    ⟨Nat.two_pow_pos _,fun i => (hw i).toSize le_rfl,
      fun i j => (hp.mat i j).neg.toSize le_rfl⟩
  have run := D.correct nz sym a₀ l h
  have y := core_paid e v g h l r (gain (initial p w₀ x)) t
  dsimp only [dispatch,dispatchFee]
  refine Bills.before run ?_ (routeSlots d (frameLimit d a))
  exact Bills.upper (f:=fun e => coreFee d n e t (initBits d a) (frameLimit d a)) y (gain_size e)

def prepare (p : Phi d) (w x : Vec d) (n : ℕ) (f : Fin d → Atom) (t a : ℕ) :=
  (initialRun p w x).trace.follow (fun P =>
    (controlRun w).trace.follow (fun A =>
      (commonRun P).trace.follow (fun C => dispatch D w (-p.A) A C P n f t a) 2) 2)
      (packetSlots d)

def prepareFee (d n t a : ℕ) :=
  let q := dispatchFee D d n t a
  let r := beforeScalar q (commonTime d) (commonWord d (initBits d a)) 2
  let v := beforeScalar r (controlTime d) (controlWord d a) 2
  beforeScalar v (initTime d) (initWord d a) (packetSlots d)

theorem prepare_paid (hp : InRange p a) (hw : ∀ i, Short (w₀ i) a)
    (hx : ∀ i, Short (x i) a) (pos : ∀ i, 0 < w₀ i)
    (small : ∀ i j, |p.A i j| ≤ 2)
    (r : f ∈ Fintype.piFinset (fun _ => atoms n)) (t : ℕ) :
    Bills (prepare D p w₀ x n f t a) (cell p w₀ x (Boundary.multiplier n f) t)
      (prepareFee D d n t a) := by
  dsimp only [prepare,prepareFee,beforeScalar]
  refine Bills.before (initial_ok hp hw hx).paid ?_ (packetSlots d)
  refine Bills.before (control_ok hw).paid ?_ 2
  refine Bills.before (common_ok (initial_size hp hw hx)).paid ?_ 2
  exact dispatch_paid D hp hw hx pos small r t

end ECDLP.Numerics.Cost
