import Review.formal.NumericalControl

/-!
# Explicit denominator product
The place set has two square matrices, two vectors and one scalar.
Each short product is folded in coordinate order.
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

def denominator (u : ℚ) := (u.den:ℚ)

def denRead (u : ℚ) : Prog ℚ := read .add 0 (denominator u)

theorem den_ok (h : Ambient.Size u (2^a)) :
    Check (denRead u) (denominator u) 1 a ∧ Short (denominator u) a :=
  ⟨(command .add (Short.zero a) (Short.nat h.1)).output (zero_add _),Short.nat h.1⟩

def rowRun (x : Vec d) := productRun d (fun i => denRead (x i))

def rowWord (d a : ℕ) := foldWord d a a
def rowTime (d : ℕ) := foldTime d 1

theorem row_ok {x : Vec d} (h : ∀ i, Ambient.Size (x i) (2^a)) :
    Check (rowRun x) (∏ i, denominator (x i)) (rowTime d) (rowWord d a) ∧
    Short (∏ i, denominator (x i)) (a*d) :=
  ⟨product_ok (fun i => den_ok (h i)),
    Short.prod univ _ (by simp) (fun i _ => (den_ok (h i)).2)⟩

def rowsRun (x : Fin d → Vec d) := productRun d (fun i => rowRun (x i))

def rowsWord (d a : ℕ) := foldWord d (rowWord d a) (a*d)
def rowsTime (d : ℕ) := foldTime d (rowTime d)

theorem rows_ok {x : Fin d → Vec d} (h : ∀ i j, Ambient.Size (x i j) (2^a)) :
    Check (rowsRun x) (∏ i, ∏ j, denominator (x i j)) (rowsTime d) (rowsWord d a) ∧
    Short (∏ i, ∏ j, denominator (x i j)) (a*d*d) :=
  ⟨product_ok (fun i => row_ok (h i)),
    Short.prod univ _ (by simp) (fun i _ => (row_ok (h i)).2)⟩

def commonRun (P : QPacket (Fin d)) : Prog ℕ := do
  let h ← rowsRun (fun i j => (P.H i j).1)
  let k ← rowsRun (fun i j => (P.H i j).2)
  let a ← rowRun P.a
  let b ← rowRun P.b
  let c ← denRead P.c
  let x ← read .mul h k
  let y ← read .mul a b
  let z ← read .mul y c
  let w ← read .mul x z
  pure w.num.toNat

def commonTime (d : ℕ) := 2*rowsTime d+2*rowTime d+5
def commonWord (d a : ℕ) :=
  rowsWord d a+rowWord d a+2*(a*d*d)+2*(a*d)+a

theorem common_ok (h : QPacket.Encoded P (2^a)) :
    Check (commonRun P) P.common (commonTime d) (commonWord d a) := by
  obtain ⟨h₁,h₂⟩ := rows_ok (x:=fun i j => (P.H i j).1) (fun i j => (h.matrix i j).1)
  obtain ⟨k₁,k₂⟩ := rows_ok (x:=fun i j => (P.H i j).2) (fun i j => (h.matrix i j).2)
  obtain ⟨a₁,a₂⟩ := row_ok h.fst
  obtain ⟨b₁,b₂⟩ := row_ok h.snd
  obtain ⟨c₁,c₂⟩ := den_ok h.phase
  unfold commonRun commonTime commonWord
  refine Check.seq (h₁.up le_rfl (by omega)) (s:=rowsTime d+2*rowTime d+5) ?_ (by omega)
  refine Check.seq (k₁.up le_rfl (by omega)) (s:=2*rowTime d+5) ?_ (by omega)
  refine Check.seq (a₁.up le_rfl (by omega)) (s:=rowTime d+5) ?_ (by omega)
  refine Check.seq (b₁.up le_rfl (by omega)) (s:=5) ?_ le_rfl
  refine Check.seq (c₁.up le_rfl (by omega)) (s:=4) ?_ (by decide)
  refine first (h₂.up (by omega)) (k₂.up (by omega)) ?_ (by decide)
  refine first (a₂.up (by omega)) (b₂.up (by omega)) ?_ (by decide)
  refine first ((a₂.times b₂).up (by omega)) (c₂.up (by omega)) ?_ (by decide)
  refine first ((h₂.times k₂).up (by omega)) (((a₂.times b₂).times c₂).up (by omega)) ?_ (by decide)
  apply Check.pure
  conv_rhs =>
    rw [←Int.toNat_natCast P.common,← Rat.num_natCast]
  congr 2
  simp only [Instr.eval,denominator,QPacket.common,QPacket.Place,QPacket.entry,
    Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_unique,Sum.elim_inl,
    Sum.elim_inr,Nat.cast_mul,Finset.prod_natCast]

end Scalar
end ECDLP.Numerics.Cost
