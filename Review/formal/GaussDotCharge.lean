import Review.formal.GaussScalarCharge

/-!
# Binary-column cost of the actual rational dot-product formula

The decoder is the mathematical interpretation of an already normalized
pair. It is unnecessary in a pair-valued implementation. Every addition
and multiplication below uses the binary scans of GaussRatCharge. The list
may be any sparse support, or the full coordinate range.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}


def value (r : Charge (ℤ × ℕ)) := Rat.divInt r.out.1 r.out.2

theorem value_eq {r : Charge (ℤ × ℕ)} (p : r.out = pair u) : value r = u := by
  rw [value,p]
  exact Rat.num_divInt_den _

theorem Sized.up (h : Sized u a) (p : a ≤ b) : Sized u b := ⟨h.1.up p,h.2.up p⟩

def dotWidth (N a e b f : ℕ) := (e+f)*(N+1)+(a+b+N)
def dotCap (N k : ℕ) := N*(rationalCap k+rationalCap k)

def inner {ι : Type} (k : ℕ) (F G : ι → ℚ) : List ι → Charge ℚ
  | [] => ⟨0,0⟩
  | i::l =>
    let x := product k (F i) (G i)
    let y := inner k F G l
    let z := plus k (value x) y.out
    ⟨value z,y.columns+(x.columns+z.columns)⟩

theorem dot_dom (n : ℕ) (r : n ≤ N) : (e+f)*n ≤ (e+f)*(N+1) :=
  Nat.mul_le_mul_left _ (r.trans (Nat.le_succ N))

theorem inner_spec {ι : Type} {F G : ι → ℚ} (q : ∀ i, Digit (F i) a e)
    (w : ∀ i, Digit (G i) b f) (l : List ι) (r : l.length ≤ N)
    (p : dotWidth N a e b f ≤ k) :
    (inner k F G l).out = (l.map (fun i => F i * G i)).sum ∧
    (inner k F G l).columns ≤ dotCap l.length k := by
  have v : e+f ≤ (e+f)*(N+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold dotWidth at p
  induction l with
  | nil => simp [inner,dotCap]
  | cons i l ih =>
    rw [List.length_cons] at r
    obtain ⟨u,c⟩ := ih (by omega)
    have s := (sized (q i)).up (show e+a ≤ k by omega)
    have t := (sized (w i)).up (show f+b ≤ k by omega)
    obtain ⟨y,g⟩ := product_bound s t
    have z := (sized ((q i).mul (w i))).up (show e+f+(a+b) ≤ k by omega)
    have L := Digit.listSum (fun j => F j * G j) l (fun j => (q j).mul (w j))
    have j := (sized L).up (show (e+f)*l.length+(a+b+l.length) ≤ k by
      have := dot_dom (e:=e) (f:=f) l.length (show l.length ≤ N by omega)
      omega)
    obtain ⟨m,h⟩ := plus_bound z j
    rw [inner]
    simp only [u,value_eq y,value_eq m,List.map_cons,List.sum_cons,List.length_cons,true_and]
    rw [dotCap,Nat.succ_mul l.length]
    exact Nat.add_le_add c (Nat.add_le_add g h)

theorem filled {F G : Fin n → ℚ} (q : ∀ i, Digit (F i) a e) (w : ∀ i, Digit (G i) b f)
    (r : n ≤ N) (p : dotWidth N a e b f ≤ k) :
    let z := inner k F G (List.finRange n)
    z.out = F ⬝ᵥ G ∧ z.columns ≤ dotCap N k := by
  obtain ⟨u,c⟩ := inner_spec q w (List.finRange n) (by simpa using r) p
  rw [← List.ofFn_eq_map,List.sum_ofFn] at u
  rw [List.length_finRange] at c
  exact ⟨u,c.trans (Nat.mul_le_mul_right _ r)⟩

theorem sparse {F G : Fin n → ℚ} (q : ∀ i, Digit (F i) a e) (w : ∀ i, Digit (G i) b f)
    (r : n ≤ N) (p : dotWidth N a e b f ≤ k) (s : Finset (Fin n)) :
    let z := inner k F G s.toList
    z.out = ∑ i ∈ s, F i * G i ∧ z.columns ≤ dotCap N k := by
  have l : s.toList.length ≤ N := by
    rw [Finset.length_toList]
    exact (Finset.card_le_univ _).trans (by simpa using r)
  obtain ⟨u,c⟩ := inner_spec q w _ l p
  rw [Finset.sum_map_toList] at u
  exact ⟨u,c.trans (Nat.mul_le_mul_right _ l)⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
