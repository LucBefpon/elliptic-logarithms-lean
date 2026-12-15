import Review.formal.GaussOffsetCharge

/-!
# Priced construction of a symplectic partner

In the reduced basis, complete the first pairing row using the same
binary Bézout extension as in the inner kernel. The inverse transpose
of the resulting unit matrix places its partner. Only the alternating
form must be changed to compute the pairing row.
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


def rowBits (N j : ℕ) := (1+(j+1))*N
def adjustWidth (N j : ℕ) := max (extendWidth N j) (elimWidth N (rowBits N j) 0)
def adjustCap (N k : ℕ) := extendCap N k+zInvCap N k+bookkeeping N k

def adjust (N k : ℕ) (J : ZMat (n+1)) : Charge (Block n n) :=
  let r := Vector.ofFn fun i : Fin n => J 0 i.succ
  let u := extend N k r.get
  let x := zInverse N k (readTable u.out)
  ⟨Block.save (Block.get x.out)ᵀ,u.columns+x.columns+bookkeeping N k⟩

theorem adjust_spec {t : State (n+1)} (g : ZLimit t.J (2^j)) (r : n+1 ≤ N)
    (p : adjustWidth N j ≤ k) :
    Block.get (adjust N k t.J).out = t.adjust ∧
    (adjust N k t.J).columns ≤ adjustCap N k ∧
    ZLimit (onTail t.adjust) (2^(partnerBits N j+1)) := by
  have v : ∀ i, |t.row i| ≤ ((2^j:ℕ):ℤ) := fun i => g 0 i.succ
  have e : (Vector.ofFn fun i : Fin n => t.J 0 i.succ).get = t.row := by
    funext i
    simp [State.row]
  have a : Fits (2^j) j := le_rfl
  have c := Nat.le_of_succ_le r
  have h := Completion.extend_limit v (Nat.two_pow_pos j)
  have f : Fits ((2 * 2^j)^n) (rowBits N j) := by
    apply ((Fits.two.mul a).pow n).up
    exact Nat.mul_le_mul (by omega : 1+j ≤ 1+(j+1)) c
  have unit := DLog.PrimitiveColumn.extend_unit t.row
  obtain ⟨x,l⟩ := extend_spec c v ((le_max_left _ _).trans p)
  obtain ⟨y,q⟩ := z_inverse (f.matrix h) unit c ((le_max_right _ _).trans p)
  simp only [adjust,e,x,y,Block.get_save]
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add l q) _,?_⟩
  · rw [State.adjust,unitInv_eq unit]
  · exact (a.partner N).succ.matrix (adjust_height g r).onTail

def prepWidth (N a b j : ℕ) :=
  max (turnWidth N a 0 b)
    (max (adjustWidth N j) (dotWidth N b 0 (partnerBits N j+1) 0))

def prepCap (N k : ℕ) := zTurnCap N k+adjustCap N k+zCap N k

def prepare (N k : ℕ) (s : State (n+2)) (M : ZMat (n+2)) :
    Charge (DLog.RationalLLL.Table (n+2)) :=
  let x := zTurn N k s.J M
  let y := adjust N k (Block.get x.out)
  let u := zProduct N k M (onTail (Block.get y.out))
  ⟨u.out,x.columns+y.columns+u.columns⟩

theorem prepare_spec {s : State (n+2)} (h : ZLimit s.J (2^a)) (g : ZLimit (SVP.basis s.G) (2^b))
    (v : ZLimit s.hkz.J (2^j)) (r : n+2 ≤ N) (p : prepWidth N a b j ≤ k) :
    let u := prepare N k s (SVP.basis s.G)
    readTable u.out = s.prepare ∧ u.columns ≤ prepCap N k := by
  obtain ⟨x,l⟩ := z_turn h g r ((le_max_left _ _).trans p)
  have e : Block.get (zTurn N k s.J (SVP.basis s.G)).out = s.hkz.J := by
    rw [x,State.hkz,State.turn,tabulate_eq]
  have q := (le_max_right _ _).trans p
  obtain ⟨y,t,w⟩ := adjust_spec v r ((le_max_left _ _).trans q)
  obtain ⟨z,c⟩ := z_product_spec g w r ((le_max_right _ _).trans q)
  simp only [prepare,e,y,z,State.prepare,tabulate_eq]
  exact ⟨rfl,Nat.add_le_add (Nat.add_le_add l t) c⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
