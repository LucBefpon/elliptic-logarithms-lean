import Review.formal.GaussIterationCharge

/-!
# Priced least common multiple of the actual input denominators

The partial lcm stays positive and divides every supplied common clearing
denominator. The product inside a single lcm step uses twice the operand
exponent. The outer fold then returns to the original bound.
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


def lcm (k x y : ℕ) : Charge ℕ :=
  let g := gcd k (2*k+2) x y
  let z := times (k+1) x y
  let w := divide (k+k+1) z.out g.out
  ⟨w.out.1,g.columns+z.columns+w.columns⟩

def lcmCap (k : ℕ) := gcdCap k+scanCap k+scanCap (k+k)

theorem lcm_spec (h : Fits x k) (g : Fits y k) (p : 0 < y) :
    (lcm k x y).out = Nat.lcm x y ∧ (lcm k x y).columns ≤ lcmCap k := by
  obtain ⟨a,c⟩ := gcd_bound h g
  obtain ⟨b,v⟩ := times_bound h g
  have t := (g.down (Nat.le_of_dvd p (Nat.gcd_dvd_right x y))).up (Nat.le_add_right k k)
  obtain ⟨q,u⟩ := divide_bound (h.mul g) t (Nat.gcd_pos_of_pos_right x p)
  simp only [lcm,a,b,q,Nat.lcm_eq_mul_div,true_and]
  exact Nat.add_le_add (Nat.add_le_add c v) u

def fold {ι : Type} (f : ℕ → ι → Charge ℕ) : List ι → ℕ → Charge ℕ
  | [],a => ⟨a,0⟩
  | i::l,a =>
    let x := f a i
    let y := fold f l x.out
    ⟨y.out,x.columns+y.columns⟩

theorem fold_spec {ι : Type} (f : ℕ → ι → Charge ℕ) (g : ℕ → ι → ℕ)
    (P : ℕ → Prop) (h : ∀ z, P z → ∀ i, (f z i).out = g z i ∧ P (g z i) ∧ (f z i).columns ≤ k)
    (l : List ι) (p : P x) :
    (fold f l x).out = l.foldl g x ∧ P (l.foldl g x) ∧ (fold f l x).columns ≤ l.length*k := by
  induction l generalizing x with
  | nil => simp [fold,p]
  | cons i l ih =>
    obtain ⟨e,q,c⟩ := h x p i
    obtain ⟨y,r,t⟩ := ih q
    simp only [fold,e,y,List.foldl_cons,List.length_cons,true_and]
    rw [Nat.succ_mul l.length,Nat.add_comm (l.length*k)]
    exact ⟨r,Nat.add_le_add c t⟩

def denRow (k : ℕ) (G : QMat n) (i : Fin n) (d : ℕ) :=
  fold (fun a j => lcm k a (G i j).den) (List.finRange n) d

def denominator (k : ℕ) (G : QMat n) :=
  fold (fun a i => denRow k G i a) (List.finRange n) 1

def denCap (N k : ℕ) := N*(N*lcmCap k)

theorem denominator_spec (h : Range G N a e) (p : e ≤ k) :
    (denominator k G).out = DLog.RationalLLL.denominator G ∧
    (denominator k G).columns ≤ denCap N k := by
  obtain ⟨D,l,t,c⟩ := h.common
  let P := fun a : ℕ => 0<a ∧ a ∣ D
  let g := fun a i => (List.finRange n).foldl (fun x j => Nat.lcm x (G i j).den) a
  have w (a) (u : P a) (i : Fin n) :
      (denRow k G i a).out = g a i ∧ P (g a i) ∧ (denRow k G i a).columns ≤ N*lcmCap k := by
    have r (z) (b : P z) (j : Fin n) :
        (lcm k z (G i j).den).out = Nat.lcm z (G i j).den ∧
        P (Nat.lcm z (G i j).den) ∧ (lcm k z (G i j).den).columns ≤ lcmCap k := by
      have d := (c i j).den_dvd l
      obtain ⟨m,x⟩ := lcm_spec ((t.up p).down (Nat.le_of_dvd l b.2))
        ((t.up p).down (Nat.le_of_dvd l d)) (G i j).den_pos
      exact ⟨m,⟨Nat.lcm_pos b.1 (G i j).den_pos,Nat.lcm_dvd b.2 d⟩,x⟩
    obtain ⟨m,y,b⟩ := fold_spec (fun z j => lcm k z (G i j).den)
      (fun z j => Nat.lcm z (G i j).den) P r (List.finRange n) u
    rw [List.length_finRange] at b
    exact ⟨m,y,b.trans (Nat.mul_le_mul_right _ h.rank)⟩
  obtain ⟨m,_,b⟩ := fold_spec (fun a i => denRow k G i a) g P w (List.finRange n)
    (show P 1 from ⟨one_pos,one_dvd _⟩)
  rw [List.length_finRange] at b
  exact ⟨m,b.trans (Nat.mul_le_mul_right _ h.rank)⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
