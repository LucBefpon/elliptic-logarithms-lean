import Review.formal.GaussSchurCharge

/-!
# Cofactors and last-coordinate normal equations in binary columns

The same elimination kernel is used for singular deletion minors. For
the inverse there is one determinant and a separate normalized division
per entry. The convention at determinant zero agrees with Mathlib.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}


variable {G : QMat n}

def determinantCap (N k : ℕ) := N*stageCap N k + frameCap k

def adjItem (k : ℕ) (G : QMat (n+1)) (i j : Fin (n+1)) : Charge ℚ :=
  let y := determinant k n (G.submatrix j.succAbove i.succAbove)
  let z := if (j.val+i.val)%2 = 0 then y.out else -y.out
  ⟨z,y.columns + frameCap k + frameCap (n+1)⟩

def adjCap (N k : ℕ) := determinantCap N k + frameCap k + frameCap N

theorem adj_item {G : QMat (n+1)} (h : Range G N a e) (p : elimWidth N a e ≤ k)
    (i j : Fin (n+1)) :
    (adjItem k G i j).out = G.adjugate i j ∧ (adjItem k G i j).columns ≤ adjCap N k := by
  have q := h.restrict (Nat.le_succ _) j.succAbove i.succAbove
  obtain ⟨v,c⟩ := fast_det q p
  rw [DLog.FastMatrix.det_eq] at v
  have t : frameCap (n+1) ≤ frameCap N := Nat.mul_le_mul_left _ (Nat.add_le_add_right h.rank _)
  refine ⟨?_,Nat.add_le_add (Nat.add_le_add_right c _) t⟩
  simp only [adjItem,v,Matrix.adjugate_fin_succ_eq_det_submatrix]
  split
  · rename_i l
    rw [(Nat.even_iff.mpr l).neg_one_pow,one_mul]
  · rename_i l
    rw [(Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp l)).neg_one_pow,neg_one_mul]

theorem adj_size (h : Range G N a e) (p : elimWidth N a e ≤ k) (i j : Fin n) :
    Sized (G.adjugate i j) k := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have q := h.restrict (Nat.le_succ _) j.succAbove i.succAbove
    have z := (returned_size q Stage.start).up ((le_max_right _ _).trans p)
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    by_cases l : Even (j.val+i.val)
    · rw [l.neg_one_pow,one_mul]
      exact z
    · rw [(Nat.not_even_iff_odd.mp l).neg_one_pow,neg_one_mul]
      exact z.neg

def invItem (k : ℕ) (G : QMat (n+1)) (d : ℚ) (i j : Fin (n+1)) : Charge ℚ :=
  let x := adjItem k G i j
  let z := quotient k x.out d
  ⟨value z,x.columns+z.columns⟩

def invCap (N k : ℕ) := determinantCap N k + N*(N*(adjCap N k+(rationalCap k+frameCap k)))

theorem inv_item {G : QMat (n+1)} (h : Range G N a e) (p : elimWidth N a e ≤ k)
    (i j : Fin (n+1)) :
    (invItem k G G.det i j).out = DLog.RationalGeometry.inverse G i j ∧
    (invItem k G G.det i j).columns ≤ adjCap N k+(rationalCap k+frameCap k) := by
  have g := (returned_size h Stage.start).up ((le_max_right _ _).trans p)
  obtain ⟨x,u⟩ := adj_item h p i j
  obtain ⟨y,t⟩ := quotient_bound (adj_size h p i j) g
  simp only [invItem,x,value_eq y]
  refine ⟨?_,Nat.add_le_add u t⟩
  rw [DLog.RationalGeometry.inverse_eq,Matrix.inv_def,Ring.inverse_eq_inv,
    Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul]

def inverse (k : ℕ) : (n : ℕ) → QMat n → Table n n × ℕ
  | 0,_ => (tab (fun i _ => i.elim0),0)
  | n+1,G =>
    let d := determinant k (n+1) G
    let x := tab (invItem k G d.out)
    (x,d.columns+columns x)

theorem inverse_spec (h : Range G N a e) (p : elimWidth N a e ≤ k) :
    read (inverse k n G).1 = DLog.RationalGeometry.inverse G ∧
    (inverse k n G).2 ≤ invCap N k := by
  cases n with
  | zero => exact ⟨Matrix.ext fun i _ => i.elim0,Nat.zero_le _⟩
  | succ n =>
    obtain ⟨v,t⟩ := fast_det h p
    rw [DLog.FastMatrix.det_eq] at v
    simp only [inverse,v]
    exact ⟨Matrix.ext fun i j => (tab_value _ _ _).trans (inv_item h p i j).1,
      Nat.add_le_add t (tab_price _ h.rank h.rank (fun i j => (inv_item h p i j).2))⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
