import Review.formal.NumericalTurnCode

/-!
# Integral shear as a stored matrix-vector product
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

open QPacket
variable {K : ZMat d}

theorem integer_size {q : ℤ} {B : ℕ} (h : |q| ≤ (B:ℤ)) (l : Fits B b) :
    Short (q:ℚ) b := (Digit.int (l.int h)).raise le_rfl (Nat.zero_le _)

def diagonal (K : ZMat d) (i : Fin d) : Prog ℚ :=
  read .mul (2:ℚ)⁻¹ (K i i)

theorem diagonal_ok (h : ZLimit K (2^b)) (i : Fin d) :
    Check (diagonal K i) (diag K i) 1 (2+b) ∧ Short (diag K i) (2+b) := by
  have y := integer_size (h i i) (show Fits (2^b) b from le_rfl)
  exact ⟨command .mul (Short.two.inverse.up (by omega)) (y.up (by omega)),
    Short.two.inverse.times y⟩

def mv (K : ZMat d) (v : Vec d) (i : Fin d) : Prog ℚ :=
  inner (fun j => pure (↑(K i j):ℚ)) (fun j => pure (v j))

theorem mv_ok {v : Vec d} (h : ZLimit K (2^b)) (e : ∀ i, Short (v i) a) (i : Fin d) :
    Check (mv K v i) ((rational K *ᵥ v) i) (innerTime d 0 0) (innerWord d b a 0 0) ∧
    Short ((rational K *ᵥ v) i) (dotBits d b a) := by
  have q (j : Fin d) : Short (rational K i j) b :=
    integer_size (h i j) (show Fits (2^b) b from le_rfl)
  exact ⟨inner_ok (fun j => ⟨Check.done _ _,q j⟩) (fun j => ⟨Check.done _ _,e j⟩),short_dot q e⟩

def slideData (P : QPacket (Fin d)) (K : ZMat d) (v : Vec d) :=
  packet d (fun i j => add (P.H i j) (0,(K i j:ℚ))) (fun i => pure (P.a i))
    (fun i => do
      let u ← read .sub (P.b i) (v i)
      let l ← diagonal K i
      read .add u l)
    (do
      let r ← inner (diagonal K) (fun i => pure (P.a i))
      let s ← read .add P.c r
      let x ← inner (fun i => pure (P.a i)) (fun i => pure (v i))
      let l ← read .div x 2
      read .sub s l)

def slideRun (P : QPacket (Fin d)) (K : ZMat d) : Prog (QPacket (Fin d)) := do
  let v ← fill d (mv K P.a)
  slideData P K v

def slideTime (d : ℕ) := d*innerTime d 0 0+
  packetTime d 2 0 3 (innerTime d 1 0+innerTime d 0 0+3)

def slideWord (d a b : ℕ) :=
  let q := dotBits d b a
  5*a+3*b+q+8+innerWord d b a 0 0+innerWord d (2+b) a (2+b) 0+innerWord d a q 0 0+
    dotBits d (2+b) a+dotBits d a q

theorem slide_ok (h : Encoded P (2^a)) (e : ZLimit K (2^b)) :
    Check (slideRun P K) (P.slide K).cache (slideTime d) (slideWord d a b) := by
  have p (i) := Short.fromSize (h.fst i)
  have q (i) := Short.fromSize (h.snd i)
  have r := Short.fromSize h.phase
  have v := mv_ok e p
  have vk := fun i => (v i).2
  have u := diagonal_ok e
  have l (i : Fin d) := (u i).2
  rw [cache_eq,slideRun,slideTime]
  dsimp only [slideWord]
  refine Check.bind ((fill_ok (fun i => (v i).1)).up le_rfl (by omega)) ?_
  refine packet_ok (P:=P.slide K) ?_ ?_ ?_ ?_
  · intro i j
    have x := integer_size (e i j) (show Fits (2^b) b from le_rfl)
    exact (add_ok (Joint.fromSize (h.matrix i j)) ((Short.zero 0).join x)).up le_rfl (by omega)
  · intro i
    exact Check.pure rfl
  · intro i
    refine first ((q i).up (by omega)) ((vk i).up (by omega)) ?_ (by decide)
    refine Check.seq ((u i).1.up le_rfl (by omega)) (s:=1) ?_ (by decide)
    exact command .add (((q i).minus (vk i)).up (by omega)) ((l i).up (by omega))
  · have a₁ := inner_ok u (fun i => ⟨Check.done _ 0,p i⟩)
    have a₂ := inner_ok (fun i => ⟨Check.done _ 0,p i⟩) (fun i => ⟨Check.done _ 0,vk i⟩)
    have s := short_dot l p
    have x := short_dot p vk
    refine Check.seq (a₁.up le_rfl (by omega)) (s:=innerTime d 0 0+3) ?_ (by omega)
    refine first (r.up (by omega)) (s.up (by omega)) ?_ (by omega)
    refine Check.seq (a₂.up le_rfl (by omega)) (s:=2) ?_ (by omega)
    refine first (x.up (by omega)) (Short.two.up (by omega)) ?_ (by decide)
    exact command .sub ((r.plus s).up (by omega)) ((x.divide Short.two).up (by omega))

end Scalar
end ECDLP.Numerics.Cost
