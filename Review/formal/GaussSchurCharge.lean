import Review.formal.GaussMatrixCharge

/-!
# Binary-column realization of a pivot, a Schur complement, and elimination

The child matrix in this determinant program is built entirely from
normalized outputs of the preceding binary arithmetic scans. The uniform
width follows from weighted minors, including at arbitrarily small
nonzero pivots. A rational zero test only inspects a numerator.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}


open DLog.Kannan (project)
open DLog.FastMatrix (det_eq)
variable {G : QMat n} {H : QMat m}

def schurWidth (a e : ℕ) := 4*(e+a)
def schurCap (k : ℕ) := rationalCap k+(rationalCap k+frameCap k)+(rationalCap k+frameCap k)

def schurEntry (k : ℕ) (G : QMat (n+1)) (i j : Fin n) : Charge ℚ :=
  let x := product k (G i.succ 0) (G 0 j.succ)
  let y := quotient k (value x) (G 0 0)
  let z := minus k (G i.succ j.succ) (value y)
  ⟨value z,x.columns+y.columns+z.columns⟩

theorem schur_entry {G : QMat (n+1)} (h : Range G N a e) (p : schurWidth a e ≤ k)
    (i j : Fin n) :
    (schurEntry k G i j).out = project G i j ∧
    (schurEntry k G i j).columns ≤ schurCap k := by
  unfold schurWidth at p
  have t := fun i j => (sized (h.digit i j)).up (show e+a ≤ k by omega)
  obtain ⟨x,c⟩ := product_bound (t i.succ 0) (t 0 j.succ)
  obtain ⟨y,d⟩ := quotient_bound
    ((sized ((h.digit i.succ 0).mul (h.digit 0 j.succ))).up (by omega : e+e+(a+a) ≤ k))
    (t 0 0)
  obtain ⟨z,f⟩ := minus_bound (t i.succ j.succ)
    ((sized (h.schur_values i j).1).up (by omega))
  simp only [schurEntry,value_eq x,value_eq y,value_eq z,project_entry,true_and]
  exact Nat.add_le_add (Nat.add_le_add c d) f

theorem schur_table {G : QMat (n+1)} (h : Range G N a e) (p : schurWidth a e ≤ k) :
    read (tab (schurEntry k G)) = project G ∧
    columns (tab (schurEntry k G)) ≤ N*(N*schurCap k) := by
  have r := Nat.le_of_succ_le h.rank
  exact ⟨Matrix.ext fun i j => (tab_value _ i j).trans (schur_entry h p i j).1,
    tab_price _ r r (fun i j => (schur_entry h p i j).2)⟩

def elimWidth (N a e : ℕ) :=
  max (schurWidth (minorBits N a e) (blockDenBits N a e)) (determinantBits N a e)

def stageCap (N k : ℕ) := N*frameCap k+N*(N*schurCap k)+rationalCap k+frameCap k

def determinant (k : ℕ) : (n : ℕ) → QMat n → Charge ℚ
  | 0,_ => ⟨1,frameCap k⟩
  | n+1,G =>
    match (List.finRange (n+1)).find? (fun i => decide (G i 0 ≠ 0)) with
    | none => ⟨0,(n+1)*frameCap k⟩
    | some i =>
      let t := tab (schurEntry k (swapRows G i))
      let z := determinant k n (read t)
      let r := product k (Recursion.signed G i) z.out
      ⟨value r,(n+1)*frameCap k+columns t+r.columns+frameCap k+z.columns⟩

theorem returned_size (h : Range H N a e) (r : Stage H n G) :
    Sized G.det (determinantBits N a e) := by
  obtain ⟨d,z⟩ := r.returned h
  refine ⟨?_,le_trans d (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))⟩
  rw [Fits,← Int.ofNat_le,Int.natCast_natAbs]
  exact z

set_option maxHeartbeats 800000 in
theorem determinant_spec (h : Range H N a e) (r : Stage H n G) (p : elimWidth N a e ≤ k) :
    (determinant k n G).out = G.det ∧
    (determinant k n G).columns ≤ n*stageCap N k + frameCap k := by
  induction n with
  | zero =>
    rw [determinant,Matrix.det_fin_zero]
    simp
  | succ n ih =>
    have t := (r.bound h).rank
    have u := Nat.mul_le_mul_right (frameCap k) t
    rw [determinant]
    split
    · rename_i q
      constructor
      · apply Eq.symm
        apply Matrix.det_eq_zero_of_column_eq_zero 0
        intro i
        simpa using List.find?_eq_none.mp q i (List.mem_finRange i)
      · dsimp only
        rw [Nat.succ_mul n (stageCap N k),stageCap]
        omega
    · rename_i i q
      have l : G i 0 ≠ 0 := by simpa using List.find?_some q
      have y : swapRows G i 0 0 ≠ 0 := by simpa [swapRows] using l
      have v : Stage H (n+1) (swapRows G i) := r.shuffle le_rfl _ _
      have g := v.bound h
      have s := (le_max_left _ _).trans p
      have z : determinantBits N a e ≤ k := (le_max_right _ _).trans p
      obtain ⟨m,w⟩ := schur_table g s
      obtain ⟨b,c⟩ := ih (v.pivot y)
      have x : Sized (Recursion.signed G i) k := by
        have ha := sized (g.digit 0 0)
        unfold schurWidth at s
        have t := ha.up (show blockDenBits N a e + minorBits N a e ≤ k by omega)
        rw [Recursion.signed]
        split
        · exact t
        · exact t.neg
      obtain ⟨d,f⟩ := product_bound x ((returned_size h (v.pivot y)).up z)
      simp only [m,b,value_eq d]
      refine ⟨signed_spec G i l,?_⟩
      rw [Nat.succ_mul n (stageCap N k),Nat.add_comm (n*stageCap N k),Nat.add_assoc (stageCap N k)]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add u w) f) _) c

theorem fast_det (h : Range G N a e) (p : elimWidth N a e ≤ k) :
    (determinant k n G).out = DLog.FastMatrix.det G ∧
    (determinant k n G).columns ≤ N*stageCap N k + frameCap k := by
  obtain ⟨u,c⟩ := determinant_spec h Stage.start p
  exact ⟨u.trans (det_eq G).symm,c.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.rank) _)⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
