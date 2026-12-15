import Review.formal.NumericalReduction

/-!
# Register code for an initial rational packet
The diagonal width precisions are exact. The stored product of the
phase matrix with the center is shared by both remaining expressions.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Binary
variable {α β : Type} {y : α} {r : β} {s j h : ℕ}
open Prog
namespace Scalar
open Matrix Finset
open scoped Matrix
variable {d s₀ : ℕ} {P : QPacket (Fin d)} {X : Fin d → ℤ}

variable {p : Phi d} {w₀ x : Vec d}

def phaseLine (p : Phi d) (x : Vec d) (i : Fin d) :=
  inner (fun j => pure (p.A i j)) (fun j => pure (x j))

def entry (p : Phi d) (w : Vec d) (i j : Fin d) : Prog Pair := do
  let z ← read .sub 0 (p.A i j)
  if i = j then
    let q ← read .mul (w i) (w i)
    let y ← read .div 1 q
    pure (y,z)
  else pure (0,z)

theorem entry_ok (e : InRange p a) (h : ∀ i, Short (w₀ i) a) (i j : Fin d) :
    Check (entry p w₀ i j)
      (Matrix.diagonal (fun i => (w₀ i^2)⁻¹) i j,-p.A i j) 3 (2*a) := by
  unfold entry
  refine first (Short.zero _) ((e.mat i j).up (by omega)) ?_ (by decide)
  by_cases l : i=j
  · subst j
    simp only [ite_true,Matrix.diagonal_apply_eq]
    refine first ((h i).up (by omega)) ((h i).up (by omega)) ?_ (by decide)
    refine first (Short.unit.up (by omega)) (((h i).times (h i)).up (by omega)) ?_ (by decide)
    exact Check.pure (by simp [Instr.eval,sq])
  · simp only [ite_eq_right l,Matrix.diagonal_apply_ne _ l]
    exact Check.pure (by simp [Instr.eval])

def initData (p : Phi d) (w x v : Vec d) :=
  packet d (entry p w) (fun i => pure (x i)) (fun i => read .add (p.b i) (v i))
    (do
      let q ← inner (fun i => pure (x i)) (fun i => pure (v i))
      let r ← read .div q 2
      let s ← inner (fun i => pure (p.b i)) (fun i => pure (x i))
      let t ← read .add r s
      read .add t p.c)

def initialRun (p : Phi d) (w x : Vec d) : Prog (QPacket (Fin d)) := do
  let v ← fill d (phaseLine p x)
  initData p w x v

def initTime (d : ℕ) :=
  d*innerTime d 0 0+packetTime d 3 0 1 (innerTime d 0 0+innerTime d 0 0+3)
def initWord (d a : ℕ) :=
  initScalar d a+innerWord d a a 0 0+innerWord d a (dotBits d a a) 0 0

theorem initial_ok (e : InRange p a) (h : ∀ i, Short (w₀ i) a)
    (u : ∀ i, Short (x i) a) :
    Check (initialRun p w₀ x) (initial p w₀ x) (initTime d) (initWord d a) := by
  have r (i : Fin d) : Check (phaseLine p x i) ((p.A *ᵥ x) i)
      (innerTime d 0 0) (innerWord d a a 0 0) :=
    inner_ok (fun j => ⟨Check.done _ _,e.mat i j⟩) (fun j => ⟨Check.done _ _,u j⟩)
  have v := short_mv e.mat u
  have tab (v : Vec d) : initial.tabQ v = v := by
    funext i
    simp [initial.tabQ,QPacket.storeVec]
  rw [initialRun,initial,tab,QPacket.cache_eq,initTime]
  unfold initWord initScalar
  refine Check.bind ((fill_ok r).up le_rfl (by omega)) ?_
  refine packet_ok ?_ ?_ ?_ ?_
  · exact fun i j => (entry_ok e h i j).up le_rfl (by omega)
  · exact fun _ => Check.pure rfl
  · exact fun i => command .add ((e.lin i).up (by omega)) ((v i).up (by omega))
  · have l := inner_ok (fun i => ⟨Check.done _ 0,u i⟩) (fun i => ⟨Check.done _ 0,v i⟩)
    have k := inner_ok (fun i => ⟨Check.done _ 0,e.lin i⟩) (fun i => ⟨Check.done _ 0,u i⟩)
    have y := short_dot u v
    have z := short_dot e.lin u
    refine Check.seq (l.up le_rfl (by omega)) (s:=innerTime d 0 0+3) ?_ (by omega)
    refine first (y.up (by omega)) (Short.two.up (by omega)) ?_ (by omega)
    refine Check.seq (k.up le_rfl (by omega)) (s:=2) ?_ (by omega)
    refine first ((y.divide Short.two).up (by omega)) (z.up (by omega)) ?_ (by decide)
    exact command .add (((y.divide Short.two).plus z).up (by omega)) (e.phase.up (by omega))

end Scalar
end ECDLP.Numerics.Cost
