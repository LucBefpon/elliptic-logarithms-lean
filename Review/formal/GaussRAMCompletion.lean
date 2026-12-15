import Review.formal.GaussRAMColumns

/-!
# Uniform integral completion, including zero and nonprimitive inputs

The running bound grows by at most twice the starting height per
index. Its binary length consequently grows at most linearly in the
number of processed columns.
-/
namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}

open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.RationalGeometry (QMat QV)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
variable {G : ∀ i, QMat (n i)} {s : Scale ι}
variable {b h N a u : ι → ℕ}

local macro "psize" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

open DLog.RationalLLL (sweep firstViolation potential coefficients corrections readTable read_store
  iterate fuel denominator)
open DLog.FastMatrix (tabulate tabulate_eq)
open DLog.Kannan (project)
variable {δ : ι → ℚ}

variable {z : ∀ i, Fin (n i) → ℤ}

def completionSmall {n : ℕ} (b k : ℕ) (S : ℤ × ZMat n) :=
  |S.1| ≤ ((2^b:ℕ):ℤ) ∧ ZLimit S.2 ((2*2^b)^k)

def completionSize (n b : ℕ) :=
  signedSize b + matrixSize n n (signedSize ((b+1)*n)) + 1

theorem completion_poly (p : Poly s n) (q : Poly s b) :
    Poly s (fun i => completionSize (n i) (b i)) :=
  ((poly_signedSize q).add
    (poly_matrixSize p p (poly_signedSize ((q.add (Bound.lit _ 1)).mul p)))).add (Bound.lit _ 1)

theorem completion_size {n b : ℕ} {j : Fin n} {S : ℤ × ZMat n}
    (h : completionSmall b j.val S) : (completionData S).size ≤ completionSize n b := by
  have y : (2*2^b)^j.val ≤ 2^((b+1)*n) := by
    rw [pow_mul,pow_succ,Nat.mul_comm (2^b)]
    exact Nat.pow_le_pow_right (by positivity) j.isLt.le
  exact Nat.add_le_add_right (Nat.add_le_add (encI_abs h.1) (zLimit_size le_rfl (h.2.mono y))) 1

theorem ZVecE.completion (w : ZVecE e z) (h : NatE e n) (p : Poly e.s n)
    (i : ∀ k, Fin (n k)) (l : NatE e (fun k => (i k).val)) :
    CompletionE e (fun k => (List.finRange (n k)).foldl (Completion.step (z k) (i k))
      (z k (i k),1)) := by
  obtain ⟨b,q,y⟩ := w.envelope h
  apply Build.foldFin (A:=fun k => ℤ × ZMat (n k)) h p.time
    (fun k => Completion.step (z k) (i k)) (fun k => (z k (i k),1))
    (fun _ => completionData) (fun k => completionSmall (b k)) _ _ (completion_poly p q)
  · intro k j s t
    exact completion_size (j:=j) t
  · exact (w.get i l).pair (ZMatE.one h p)
  · intro κ f ρ t j s a _ v
    exact CompletionE.step (S:=s) v (w.lift t) (h.lift t) (t.poly p) (fun k => i (ρ k)) j
      (l.lift t) a
  · intro k
    exact ⟨y k _,ZLimit.one _⟩
  · intro k j s t
    obtain ⟨u,v⟩ := Completion.step_limit (y k) (Nat.two_pow_pos _) (i k) j t.1 t.2
    exact ⟨u,by rw [pow_succ']; exact v⟩

theorem ZVecE.extendSucc {z : ∀ i, Fin (n i+1) → ℤ}
    (w : ZVecE e z) (h : NatE e n) (p : Poly e.s n) :
    ZMatE e (fun i => DLog.PrimitiveColumn.extend (z i)) := by
  let j : ∀ i, Fin (n i+1) := fun _ => 0
  have l := NatE.lit e 0
  have t := p.add (Bound.lit _ 1)
  have v := w.completion h.next t j l
  apply MatE.congr (v.finish h.next t j l)
  intro i
  rw [Completion.extend_eq,dite_eq_left (Nat.succ_pos _)]
  rfl

theorem ZVecE.extend (w : ZVecE e z) (h : NatE e n) (p : Poly e.s n) :
    ZMatE e (fun i => DLog.PrimitiveColumn.extend (z i)) := by
  apply Build.rankCases (A:=fun n => Fin n → ℤ) z (fun _ => vectorData encI)
    (fun _ v => matrixData encI (DLog.PrimitiveColumn.extend v)) w h p
  · intro κ f x _
    exact NatE.lit f 0
  · intro κ f m x v y t
    exact extendSucc v y t

end ECDLP.RAM
