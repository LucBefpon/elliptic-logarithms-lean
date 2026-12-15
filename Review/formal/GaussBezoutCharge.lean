import Review.formal.GaussRunCharge

/-!
# Binary price of the actual Bézout coefficients

Two rows share one division. Euclid.Safe bounds each row including
the last update and gives a fixed linear budget of division rounds.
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


open Euclid (Safe steps steps_le)

def bezoutStep (k : ℕ) :=
  scanCap k+(scanCap k+frameCap k)+(scanCap k+frameCap k)+2*frameCap (k+k+1)

def bezoutAux (k : ℕ) : ℕ → ℕ → ℤ → ℤ → ℕ → ℤ → ℤ → Charge (ℕ × ℤ × ℤ)
  | 0,_,_,_,b,u,v => ⟨(b,u,v),0⟩
  | f+1,a,s,t,b,u,v =>
    if a = 0 then ⟨(b,u,v),0⟩ else
      let d := divide (k+1) b a
      let x := signed k d.out.1 s
      let y := signed k d.out.1 t
      let z := bezoutAux k f d.out.2 (u-x.out) (v-y.out) a s t
      ⟨z.out,z.columns+(d.columns+x.columns+y.columns+2*frameCap (k+k+1))⟩

theorem bezout_aux {s t u v : ℤ} (h : Safe a b s u (2^k)) (g : Safe a b t v (2^k))
    (r : steps a b ≤ f) :
    (bezoutAux k f a s t b u v).out = Nat.xgcdAux a s t b u v ∧
    (bezoutAux k f a s t b u v).columns ≤ f*bezoutStep k := by
  induction f generalizing a b s t u v with
  | zero =>
    rw [steps] at r
    split at r
    · rename_i e
      rw [e,bezoutAux,Nat.xgcd_zero_left]
      exact ⟨rfl,Nat.zero_le _⟩
    · omega
  | succ f ih =>
    by_cases e : a = 0
    · simp [e,bezoutAux,Nat.xgcd_zero_left]
    have p := Nat.pos_of_ne_zero e
    obtain ⟨d,c⟩ := divide_bound (k:=k) h.prev h.r p
    have z : Fits (b/a:ℤ).natAbs k := by
      rw [← Int.natCast_ediv,Int.natAbs_natCast]
      exact h.scratch.1
    obtain ⟨x,l⟩ := signed_bound z h.coeff
    obtain ⟨y,m⟩ := signed_bound z g.coeff
    rw [steps,dite_eq_right e] at r
    obtain ⟨q,t⟩ := ih (h.step e) (g.step e) (by omega)
    rw [bezoutAux,ite_eq_right e,Nat.xgcdAux_rec p]
    simp only [d,Int.natCast_ediv,x,y] at q t ⊢
    rw [q,Nat.succ_mul f (bezoutStep k)]
    exact ⟨rfl,Nat.add_le_add t (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c l) m) _)⟩

def bezout (k : ℕ) (x y : ℤ) : Charge (ℕ × ℤ × ℤ) :=
  let t := bezoutAux k (2*k+2) x.natAbs 1 0 y.natAbs 0 1
  let a := if x < 0 then -t.out.2.1 else t.out.2.1
  let b := if y < 0 then -t.out.2.2 else t.out.2.2
  ⟨(t.out.1,a,b),t.columns+2*frameCap k⟩

def bezoutCap (k : ℕ) := (2*k+2)*bezoutStep k+2*frameCap k

theorem bezout_spec {i j : ℤ} (h : Fits i.natAbs k) (g : Fits j.natAbs k) :
    (bezout k i j).out = (Int.gcd i j,Int.gcdA i j,Int.gcdB i j) ∧
    (bezout k i j).columns ≤ bezoutCap k := by
  have s := Euclid.registers h g (Or.inl Euclid.Row.start)
  have t := Euclid.registers h g (Or.inr Euclid.Row.start)
  obtain ⟨x,c⟩ := bezout_aux s t (steps_le h _)
  rw [Nat.xgcdAux_val,Nat.xgcd_val] at x
  refine ⟨?_,Nat.add_le_add_right c _⟩
  simp only [bezout,x,Int.gcd_def]
  cases i <;> cases j <;> simp [Int.gcdA,Int.gcdB]

end ECDLP.Gauss.Quotient.Recursion.Binary
