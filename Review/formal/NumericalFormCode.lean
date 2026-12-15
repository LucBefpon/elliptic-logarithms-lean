import Review.formal.NumericalSumCode

/-!
# Program for the two quadratic forms
Only the stored rational packet is read. In particular an entry of the
final matrix never recomputes an earlier Fourier step.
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

def inner (f g : Fin d → Prog ℚ) :=
  sumRun univ fun i => do
    let x ← f i
    let y ← g i
    read .mul x y

def innerTime (d t s : ℕ) := foldTime d (t+s+1)
def innerWord (d a b k j : ℕ) := foldWord d (k+j+a+b) (a+b)

theorem inner_ok {f g : Fin d → Prog ℚ} {x y : Vec d}
    (e : ∀ i, Check (f i) (x i) t k ∧ Short (x i) a)
    (l : ∀ i, Check (g i) (y i) s j ∧ Short (y i) b) :
    Check (inner f g) (x ⬝ᵥ y) (innerTime d t s) (innerWord d a b k j) := by
  refine sum_ok (show (univ : Finset (Fin d)).card ≤ d by simp) ?_
  intro i _
  obtain ⟨u,v⟩ := e i
  obtain ⟨r,w⟩ := l i
  refine ⟨?_,v.times w⟩
  refine Check.seq (u.up le_rfl (by omega)) (s:=s+1) ?_ (by omega)
  refine Check.seq (r.up le_rfl (by omega)) (s:=1) ?_ le_rfl
  exact command .mul (v.up (by omega)) (w.up (by omega))

def offsetRun (P : QPacket (Fin d)) (X : Fin d → ℤ) (i : Fin d) :=
  read .sub (X i) (P.a i)

theorem offset_ok (h : QPacket.Encoded P (2^a)) (e : X ∈ Fintype.piFinset (edges P s₀))
    (i : Fin d) :
    Check (offsetRun P X i) (P.offset X i) 1 (diffBits d s₀ a) ∧
    Short (P.offset X i) (diffBits d s₀ a) := by
  have u := Short.integer (vertex_size h e i)
  have v := Short.fromSize (h.fst i)
  exact ⟨command .sub (u.up (by unfold diffBits;omega)) (v.up (by unfold diffBits;omega)),
    u.minus v⟩

def lineRun (P : QPacket (Fin d)) (X : Fin d → ℤ) :=
  inner (fun i => pure (P.b i)) (offsetRun P X)

def formRun (P : QPacket (Fin d)) (X : Fin d → ℤ) (c : Pair → ℚ) :=
  inner (offsetRun P X) (fun i => inner (fun j => pure (c (P.H i j))) (offsetRun P X))

def lineWord (d a o : ℕ) := innerWord d a o 0 o
def formWord (d a o : ℕ) := innerWord d o (dotBits d a o) o (lineWord d a o)
def formTime (d : ℕ) := innerTime d 1 (innerTime d 0 1)

theorem line_ok (h : QPacket.Encoded P (2^a)) (e : X ∈ Fintype.piFinset (edges P s₀)) :
    Check (lineRun P X) (P.b ⬝ᵥ P.offset X) (innerTime d 0 1) (lineWord d a (diffBits d s₀ a)) :=
  inner_ok (fun i => ⟨Check.done _ _,Short.fromSize (h.snd i)⟩) (offset_ok h e)

theorem form_ok (h : QPacket.Encoded P (2^a)) (e : X ∈ Fintype.piFinset (edges P s₀))
    {c : Pair → ℚ} (l : ∀ i j, Short (c (P.H i j)) a) :
    Check (formRun P X c) (P.offset X ⬝ᵥ P.H.map c *ᵥ P.offset X) (formTime d)
      (formWord d a (diffBits d s₀ a)) := by
  have o := offset_ok h e
  refine inner_ok o ?_
  intro i
  exact ⟨inner_ok (fun j => ⟨Check.done _ _,l i j⟩) o,short_dot (l i) (fun j => (o j).2)⟩

def angleRun (P : QPacket (Fin d)) (X : Fin d → ℤ) : Prog ℚ := do
  let r ← lineRun P X
  let l ← read .add r P.c
  let v ← formRun P X Prod.snd
  let w ← read .div v 2
  read .sub l w

def angleTime (d : ℕ) := innerTime d 0 1 + formTime d + 3
def angleWord (d s a : ℕ) := lineWord d a (diffBits d s a)+formWord d a (diffBits d s a)
  + formBits d s a

theorem angle_ok (h : QPacket.Encoded P (2^a)) (e : X ∈ Fintype.piFinset (edges P s₀)) :
    Check (angleRun P X) (P.angle X) (angleTime d) (angleWord d s₀ a) := by
  have o := fun i => (offset_ok h e i).2
  have l := short_dot (fun i => Short.fromSize (h.snd i)) o
  have b := Short.fromSize h.phase
  have i (j k : Fin d) : Short ((P.H.map Prod.snd) j k) a := Short.fromSize (h.matrix j k).2
  have v := short_dot o (short_mv i o)
  unfold angleRun angleTime angleWord
  dsimp only [formBits]
  refine Check.seq ((line_ok h e).up le_rfl (by omega)) (s:=formTime d+3) ?_ (by omega)
  refine first (l.up (by omega)) (b.up (by omega)) ?_ (by omega)
  refine Check.seq ((form_ok h e (c:=Prod.snd) i).up le_rfl (by omega)) (s:=2) ?_ (by omega)
  refine first (v.up (by omega)) (Short.two.up (by omega)) ?_ (by decide)
  exact command .sub ((l.plus b).up (by omega)) ((v.divide Short.two).up (by omega))

end Scalar
end ECDLP.Numerics.Cost
