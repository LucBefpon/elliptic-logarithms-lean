import Review.formal.NumericalEdgeSize

/-!
# Arithmetic schedules for the numerical evaluation

Only result is operational. The other projections are ghost counters
which may be discarded. The high water mark counts scalar slots. The
exponent k permits one additional magnitude bit and a sign. Bounds
for binary column scans are accounted separately. Inputs are tables.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Matrix Finset
open scoped Matrix
variable {d : ℕ} {p : Phi d} {w₀ x : Vec d} {P : QPacket (Fin d)}

structure Run (α : Type) where
  result : α
  ticks : ℕ
  live : ℕ
  word : ℕ

variable {α β : Type} {R : Run α} {x₁ : α} {y₁ : β} {l s j : ℕ}

def Run.step (x : α) (t s a : ℕ) : Run α := ⟨x,t,s,a⟩

def Run.frame (R : Run α) (t s a : ℕ) : Run α :=
  ⟨R.result,t+R.ticks,s+R.live,max a R.word⟩

def Run.follow (R : Run α) (f : α → Run β) (held : ℕ) : Run β :=
  let r := f R.result
  ⟨r.result,R.ticks+r.ticks,max R.live (held+r.live),max R.word r.word⟩

structure Paid (r : Run α) (y : α) (t s a : ℕ) : Prop where
  result : r.result = y
  ticks : r.ticks ≤ t
  live : r.live ≤ s
  word : r.word ≤ a

theorem Paid.step (x : α) (t s a : ℕ) : Paid (Run.step x t s a) x t s a :=
  ⟨rfl,le_rfl,le_rfl,le_rfl⟩

theorem Paid.output (h : Paid R x₁ t s a) {x₂ : α} (q : x₁ = x₂) : Paid R x₂ t s a :=
  ⟨h.result.trans q,h.ticks,h.live,h.word⟩

theorem Paid.up (h : Paid R x₁ t s a) (ht : t ≤ k) (hs : s ≤ l) (ha : a ≤ b) :
    Paid R x₁ k l b :=
  ⟨h.result,h.ticks.trans ht,h.live.trans hs,h.word.trans ha⟩

theorem Paid.frame (h : Paid R x₁ t s a) (k l b : ℕ) :
    Paid (R.frame k l b) x₁ (k+t) (l+s) (max b a) :=
  ⟨h.result,Nat.add_le_add_left h.ticks _,Nat.add_le_add_left h.live _,max_le_max le_rfl h.word⟩

theorem Paid.follow (h : Paid R x₁ t s a) {f : α → Run β} (g : Paid (f x₁) y₁ k l b)
    (j : ℕ) : Paid (R.follow f j) y₁ (t+k) (max s (j+l)) (max a b) := by
  have p : Paid (f R.result) y₁ k l b := h.result.symm ▸ g
  exact ⟨p.result,Nat.add_le_add h.ticks p.ticks,max_le_max h.live
    (Nat.add_le_add_left p.live _),max_le_max h.word p.word⟩

def sizeQ (u : ℚ) := max (Parameters.bits u.num.natAbs) (Parameters.bits u.den)

def sizePair (z : Pair) := max (sizeQ z.1) (sizeQ z.2)

theorem Short.width (h : Short u a) : sizeQ u ≤ 2*a+1 :=
  (max_le (bits_le h.encoded.1) (bits_le h.encoded.2)).trans (by omega)

theorem Joint.width (h : Joint z a) : sizePair z ≤ 2*a+1 :=
  max_le h.fst.width h.snd.width

theorem Short.pack (h : Short u a) (n : ℕ) :
    Fits (Stream.pack n u).natAbs (a+n) :=
  (h.times (power_two n)).floor

def round (n : ℕ) (R : Run ℚ) : Run ℤ :=
  R.follow (fun q => Run.step (Stream.pack n q) (n+4) 6 (sizeQ q+2*n+4)) 2

theorem round_paid {R : Run ℚ} (h : Paid R u t s b) (e : Short u a) (n : ℕ) :
    Paid (round n R) (Stream.pack n u) (t+(n+4)) (max s 8) (max b (2*(a+n)+5)) := by
  have g := Paid.step (Stream.pack n u) (n+4) 6 (sizeQ u+2*n+4)
  refine Paid.follow (l:=6) (f:=fun q => Run.step (Stream.pack n q) (n+4) 6 (sizeQ q+2*n+4)) h ?_ 2
  exact g.up le_rfl le_rfl (by have := e.width;omega)

end ECDLP.Numerics.Cost
