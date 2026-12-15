import Review.formal.NumericalGrowthSetup
import Review.formal.NumericalSharp

/-!
# Complete numerical evaluation from a stored table
Both Cartesian streams, all regulated scalar estimates, the boundary
program and the full matrix transformation occur in the arithmetic
schedule. Index preparation is separate from the scalar charges.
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

variable {lo B : Fin d → ℤ} (D : Reduction)

structure Ready (lo B : Fin d → ℤ) (p : Phi d) (a : ℕ) : Prop where
  phase : InRange p a
  origin : ∀ i, Fits (lo i).natAbs a
  side : ∀ i, Fits (B i).natAbs a
  pos : ∀ i, 0 < B i
  small : ∀ i j, |p.A i j| ≤ 2

theorem InRange.extend (h : InRange p a) (l : a ≤ b) : InRange p b :=
  ⟨fun i j => (h.mat i j).up l,fun i => (h.lin i).up l,h.phase.up l⟩

def tileRun (p : Phi d) (n : ℕ) (lo B : Fin d → ℤ) (t a : ℕ) (f : Fin d → Atom) :=
  (axesRun n lo B f).trace.follow (fun u =>
    prepare D p (fun i => (u i).1) (fun i => (u i).2) n f t (inputBits n a)) (4*d)

def tileFee (d n t a : ℕ) := beforeScalar (prepareFee D d n t (inputBits n a))
  (d*(levels n+7)) (inputBits n a) (4*d)

theorem tile_paid (h : Ready lo B p a)
    (r : f ∈ Fintype.piFinset (fun _ => atoms n)) (t : ℕ) :
    Bills (tileRun D p n lo B t a f) (term p n lo B t f) (tileFee D d n t a) := by
  have e := Fintype.mem_piFinset.mp r
  have y := axes_ok r h.origin h.side
  unfold tileRun tileFee beforeScalar
  refine Bills.before y.paid ?_ (4*d)
  exact prepare_paid D (h.phase.extend (by unfold inputBits;omega))
    (fun i => span_size (e i) (h.side i))
    (fun i => center_size (e i) (h.origin i) (h.side i))
    (fun i => span_pos _ (h.pos i) _) h.small r t

def mixRun (p : Phi d) (n : ℕ) (lo B : Fin d → ℤ) (t a : ℕ) :=
  let k := tileBits d n+t+1
  streamed (fun _ => atoms n) k (tileRun D p n lo B k a)

def mixFee (d n t a : ℕ) :=
  let k := tileBits d n+t+1
  (tileFee D d n k a).stream d (bandCount n) k

theorem mix_paid (h : Ready lo B p a) (n t : ℕ) :
    Bills (mixRun D p n lo B t a) (mixture p n lo B t) (mixFee D d n t a) := by
  have l : ∀ _ : Fin d, (atoms n).card ≤ bandCount n := fun _ => node_count n
  exact Bills.stream (v:=fun _ : Fin d => atoms n) (q:=tileFee D d n (tileBits d n+t+1) a)
    (r:=tileRun D p n lo B (tileBits d n+t+1) a) (g:=term p n lo B (tileBits d n+t+1))
    l (fun _ r => tile_paid D h r _) _

def tableRun (p : Phi d) (lo B : Fin d → ℤ) (a : ℕ) :=
  round 4 (mixRun D (materialize p) (inputSize B) lo B 6 a)

def tablePrice (d n a : ℕ) : Price :=
  let q := mixFee D d n 6 a
  ⟨q.time+8,max q.space 8,max q.word (2*(q.output+4)+5)⟩

theorem table_paid (h : Ready lo B p a) (T : ℕ) :
    let q := tablePrice D d (inputSize B) a
    Paid (tableRun D p lo B a) (sharp lo B T p) q.time q.space q.word := by
  have u := mix_paid D h (inputSize B) 6
  rw [tableRun,sharp,materialize_eq]
  exact round_paid u.paid u.size 4

theorem size_le (h : ∀ i, Fits (B i).natAbs a) :
    inputSize B ≤ d+(d+a+1) :=
  Nat.add_le_add_left (bits_le (nat_sum univ _ (show (univ : Finset (Fin d)).card ≤ d by simp)
    (fun i _ => h i))) _

end ECDLP.Numerics.Cost
