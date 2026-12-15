import Review.formal.NumericalBlockCost

/-!
# Sequencing the finite tables
Each entry is computed once in coordinate order. After construction the
downstream code uses only the captured entries. Fin.cons can be replaced
by a vector write with the same coordinate semantics.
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

def fill : (n : ℕ) → (Fin n → Prog α) → Prog (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n+1, f => do
    let x ← f 0
    let y ← fill n (Fin.tail f)
    pure (Fin.cons x y)

theorem fill_ok {f : Fin d → Prog α} {g : Fin d → α}
    (h : ∀ i, Check (f i) (g i) t a) : Check (fill d f) g (d*t) a := by
  induction d with
  | zero => rw [fill]; exact Check.pure (Subsingleton.elim _ _)
  | succ d ih =>
    rw [fill,Nat.succ_mul]
    refine Check.seq (h 0) (s:=d*t) ?_ (by omega)
    refine Check.seq (ih (f:=Fin.tail f) (g:=Fin.tail g) (fun j => h j.succ)) (s:=0) ?_ le_rfl
    exact Check.pure (Fin.cons_self_tail g)

def grid (d : ℕ) (f : Fin d → Fin d → Prog α) : Prog (Matrix (Fin d) (Fin d) α) := do
  let x ← fill d (fun i => fill d (f i))
  pure (Matrix.of x)

theorem grid_ok {f : Fin d → Fin d → Prog α} {M : Matrix (Fin d) (Fin d) α}
    (h : ∀ i j, Check (f i j) (M i j) t a) :
    Check (grid d f) M (d*(d*t)) a := by
  unfold grid
  refine Check.seq (fill_ok (g:=fun i j => M i j) (fun i => fill_ok (h i))) (s:=0) ?_ le_rfl
  exact Check.pure rfl

def packet (d : ℕ) (h : Fin d → Fin d → Prog Pair) (a b : Fin d → Prog ℚ)
    (c : Prog ℚ) : Prog (QPacket (Fin d)) := do
  let H ← grid d h
  let x ← fill d a
  let y ← fill d b
  let z ← c
  pure ⟨H,x,y,z⟩

def packetTime (d r x y z : ℕ) := d*(d*r)+(d*x+(d*y+z))

theorem packet_ok {f : Fin d → Fin d → Prog Pair} {x y : Fin d → Prog ℚ} {c : Prog ℚ}
    (e : ∀ i j, Check (f i j) (P.H i j) t a)
    (l : ∀ i, Check (x i) (P.a i) s a)
    (g : ∀ i, Check (y i) (P.b i) j a) (w : Check c P.c k a) :
    Check (packet d f x y c) P (packetTime d t s j k) a := by
  unfold packet packetTime
  refine Check.bind (grid_ok e) ?_
  refine Check.bind (fill_ok l) ?_
  refine Check.bind (fill_ok g) ?_
  refine Check.seq w (s:=0) ?_ le_rfl
  exact Check.pure rfl

end Scalar
end ECDLP.Numerics.Cost
