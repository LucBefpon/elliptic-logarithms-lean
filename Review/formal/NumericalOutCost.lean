import Review.formal.NumericalStreamCost

/-!
# The two-level dyadic stream, including the numeric value of its output
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Matrix Finset
open scoped Matrix
variable {d : ℕ} {p : Phi d} {w₀ x : Vec d} {P : QPacket (Fin d)}

variable {α : Type} {s : ℕ}
variable {w' : Fin d → Finset α} {f : (Fin d → α) → ℚ} {r : (Fin d → α) → Run ℚ}

def unpack (n : ℕ) (x : ℤ) : Run ℚ :=
  Run.step ((x:ℚ)/(2:ℚ)^n) (n+4) 6 (Parameters.bits x.natAbs + 2*n+4)

def streamed (w : Fin d → Finset α) (n : ℕ) (r : (Fin d → α) → Run ℚ) : Run ℚ :=
  (visit d w (fun y => round n (r y))).follow (unpack n) 1

def streamTime (d m n t : ℕ) := elapsed d m (t+(n+4))+(n+4)
def streamSpace (d s : ℕ) := 6*d+s+8
def streamSize (d m n a : ℕ) := a+n+d*m+(n+n)
def streamWord (d m n a b : ℕ) := max b (2*streamSize d m n a+6)

structure Quoted (R : Run ℚ) (u : ℚ) (t s b a : ℕ) : Prop where
  paid : Paid R u t s b
  size : Short u a

theorem Quoted.up {R : Run ℚ} {y j : ℕ} (h : Quoted R u t s b a)
    (ht : t ≤ k) (hs : s ≤ m) (hb : b ≤ j) (ha : a ≤ y) : Quoted R u k m j y :=
  ⟨h.paid.up ht hs hb,h.size.up ha⟩

theorem streamed_paid (h : ∀ i, (w' i).card ≤ m)
    (p : ∀ y ∈ Fintype.piFinset w', Quoted (r y) (f y) t s b a) (n : ℕ) :
    Quoted (streamed w' n r) (Stream.out w' n f)
      (streamTime d m n t) (streamSpace d s) (streamWord d m n a b) (streamSize d m n a) := by
  let g := fun y => Stream.pack n (f y)
  let v := visit d w' fun y => round n (r y)
  let y := Stream.sum d w' g
  have c := visit_scored (r:=fun y => round n (r y)) (f:=g) h
    (fun x l => ⟨round_paid (p x l).paid (p x l).size n,(p x l).size.pack n⟩)
  have z : Fits y.natAbs (a+n+d*m) := by unfold y;rw [←c.same]; exact c.size
  refine ⟨?_,(Short.integer z).divide (power_two n)⟩
  have e : Paid v y (elapsed d m (t+(n+4))) (6*d+max s 8)
      (max (max b (2*(a+n)+5)) (a+n+d*m+1)) :=
    ⟨c.same,(Nat.le_add_right _ _).trans c.ticks,c.live,c.word⟩
  have u : Paid (unpack n y) ((y:ℚ)/(2:ℚ)^n) (n+4) 6 (a+n+d*m+1+2*n+4) :=
    ⟨rfl,le_rfl,le_rfl,Nat.add_le_add_right (Nat.add_le_add_right (bits_le z) _) _⟩
  exact (e.follow (f:=unpack n) u 1).up le_rfl (by unfold streamSpace;omega)
    (by unfold streamWord streamSize;omega)

end ECDLP.Numerics.Cost
