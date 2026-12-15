import Review.formal.GaussPrepareCharge

/-!
# Binary costs for passing to and returning from a symplectic quotient

The child takes the Schur projection and drops the partner. On return
the integer lift using the floor of the minimizer is computed once per child column.
-/


namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalLLL (coefficients corrections corrections_apply readTable firstViolation
  sweep read_store sizeReduce)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)
variable {G : QMat n} {H : QMat m} {δ : ℚ} {T : ZMat n}

open DLog.GramMatrix (change onPrefix)
open DLog.Kannan (Step reduce save onTail project tailStep improve finish save_matrix)
open DLog.ReductionSpec (cost loopWork lastWork shorten)
open DLog.RationalLLL (lll gauss)
open DLog.GramShortest (first search vector)

variable {A B D E R P L c j l : ℕ}

open ECDLP.Gauss.Quotient.Table (Block)
variable {t : State n}


def enterWidth (N a e b : ℕ) :=
  max (turnWidth N a 0 b) (max (turnWidth N a e b) (schurWidth a e))

def enterCap (N k : ℕ) :=
  zTurnCap N k+turnCap N k+N*(N*schurCap k)+bookkeeping N k

def enter (N k : ℕ) (t : State (n+2)) (M : ZMat (n+2)) :
    Charge (QMat (n+2) × State n) :=
  let j := zTurn N k t.J M
  let g := turn k t.G M
  let H := read g.1
  let G := tab (schurEntry k H)
  let s : State n := ⟨tabulate (tail (read G)),tabulate (tail (tail (Block.get j.out)))⟩
  ⟨(H,s),j.columns+g.2+columns G+bookkeeping N k⟩

theorem enter_spec {s : State (n+2)} (h : Range s.G N a e) (g : ZLimit s.J (2^a))
    (m : ZLimit s.prepare (2^b)) (v : Range (s.turn s.prepare).G N a e)
    (p : enterWidth N a e b ≤ k) :
    let u := enter N k s s.prepare
    u.out = ((s.turn s.prepare).G,nextState s) ∧ u.columns ≤ enterCap N k := by
  have l := (le_max_right _ _).trans p
  obtain ⟨x,c⟩ := z_turn g m h.rank ((le_max_left _ _).trans p)
  obtain ⟨y,d⟩ := turn_spec h m ((le_max_left _ _).trans l)
  obtain ⟨z,q⟩ := schur_table v ((le_max_right _ _).trans l)
  have t : read (turn k s.G s.prepare).1 = (s.turn s.prepare).G := y
  have w : Block.get (zTurn N k s.J s.prepare).out = (s.turn s.prepare).J := by
    rw [x,State.turn,tabulate_eq]
  simp only [enter,t,w,z]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c d) q) _⟩

def returnWidth (N a e b c : ℕ) :=
  max (offsetWidth N a e b) (dotWidth N c 0 (liftBits N a e b) 0)
def returnCap (N k : ℕ) := offsetsCap N k+zCap N k

def assemble (N k : ℕ) (G : QMat (n+2)) (M : ZMat (n+2)) (X : Columns n d) :
    Charge (Block (n+2) (d+1)) :=
  let v := offsets N k G X
  let z := zMatrix N k M (Block.get v.out)
  ⟨z.out,v.columns+z.columns⟩

theorem assemble_spec {G : QMat (n+2)} {M : ZMat (n+2)} {X : Columns n d}
    (h : Range G N a e) (g : ZLimit X (2^b)) (u : ZLimit M (2^c)) (r : d+1 ≤ N)
    (p : returnWidth N a e b c ≤ k) :
    Block.get (assemble N k G M X).out = M * complete G X ∧
    (assemble N k G M X).columns ≤ returnCap N k := by
  obtain ⟨v,t⟩ := offsets_spec h g (Nat.le_of_succ_le r) ((le_max_left _ _).trans p)
  obtain ⟨z,w⟩ := z_matrix u (lifted_limit h g) h.rank h.rank r ((le_max_right _ _).trans p)
  simp only [assemble,v,z,true_and]
  exact Nat.add_le_add t w

end ECDLP.Gauss.Quotient.Recursion.Binary
