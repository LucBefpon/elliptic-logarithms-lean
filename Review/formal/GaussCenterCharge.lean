import Review.formal.GaussCofactorCharge

/-!
# Binary realization of the search center at an arbitrary partial node

Each fixed coordinate contributes one exact vector update. A single
inverse of the remaining principal block, followed by one dot product,
gives the center. The bound counts arithmetic and charges for reversing
both lists with room for all coefficients. It does not materialize any
tree of partial assignments.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalCenters (minor blockCenter blockSq)
variable {G : QMat n} {V : QV n} {z : List ℤ}


def centerWidth (N a e b : ℕ) :=
  max (elimWidth N a e)
    (max (e*N+e+(a+b+N)) (dotWidth N (inverseEntryBits N a e) (inverseEntryBits N a e)
      (a+b+N) (e*N)))

def updateCell (k : ℕ) (G : QMat (n+1)) (V : QV (n+1)) (x : ℤ) (i : Fin n) : Charge ℚ :=
  let a := product k (G i.castSucc (Fin.last n)) x
  let z := plus k (value a) (V i.castSucc)
  ⟨value z,a.columns+z.columns⟩

theorem update_spec {G : QMat (n+1)} {V : QV (n+1)} {x : ℤ} (h : Range G N a e)
    (v : Shift V a e b d) (r : d+(n+1) ≤ N) (q : |x| ≤ ((2^b:ℕ):ℤ))
    (p : centerWidth N a e b ≤ k) (i : Fin n) :
    (updateCell k G V x i).out = DLog.RationalCenters.update G V x i ∧
    (updateCell k G V x i).columns ≤ rationalCap k + rationalCap k := by
  unfold centerWidth at p
  have l := Nat.mul_le_mul_left e (show d ≤ N by omega)
  have g := h.digit i.castSucc (Fin.last n)
  have z := Digit.int q
  obtain ⟨m,t⟩ := product_bound ((sized g).up (by omega : e+a ≤ k)) ((sized z).up (by omega))
  obtain ⟨u,c⟩ := plus_bound ((sized (g.mul z)).up (by omega : e+0+(a+b) ≤ k))
    ((sized (v i.castSucc)).up (by omega))
  simp only [updateCell,value_eq m,value_eq u]
  exact ⟨rfl,Nat.add_le_add t c⟩

def updateCap (N k : ℕ) := dotCap N k + (2*N+2)*frameCap k
def centerBase (N k : ℕ) := invCap N k+dotCap N k+frameCap k
def centerCap (N k : ℕ) := centerBase N k + N*updateCap N k

def centers (N k : ℕ) : (n : ℕ) → QMat n → QV n → List ℤ → Charge ℚ
  | 0,_,_,_ => ⟨0,0⟩
  | n+1,G,V,z =>
    match z.reverse with
    | [] =>
      let x := inverse k (n+1) G
      let r := inner k ((read x.1) (Fin.last n)) V (List.finRange (n+1))
      ⟨-r.out,x.2+r.columns+frameCap k⟩
    | i::t =>
      let a := Vector.ofFn (updateCell k G V i)
      let y := centers N k n (minor G) (fun j => (a.get j).out) t.reverse
      ⟨y.out,y.columns+((∑ j, (a.get j).columns)+(2*N+2)*frameCap k)⟩

set_option maxHeartbeats 800000 in
theorem centers_spec (h : Range G N a e) (v : Shift V a e b d) (r : d+n ≤ N)
    (q : ListCap z b) (l : z.length ≤ N) (p : centerWidth N a e b ≤ k) :
    (centers N k n G V z).out = blockCenter G V (fun _ => 0) z ∧
    (centers N k n G V z).columns ≤ centerBase N k + n*updateCap N k := by
  induction n generalizing d z with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ n ih =>
    rw [centers,blockCenter]
    have u := q.reverse
    cases e₀ : z.reverse with
    | nil =>
      have t := inverse_spec h ((le_max_left _ _).trans p)
      have g (i) : Digit (V i) (a+b+N) (e*N) :=
        (v i).raise (by omega) (Nat.mul_le_mul_left _ (by omega))
      have s := filled (h.inverse (Fin.last n)) g h.rank
        ((le_max_right _ _).trans ((le_max_right _ _).trans p))
      simp only [t.1,s.1]
      exact ⟨rfl,(Nat.add_le_add_right (Nat.add_le_add t.2 s.2) _).trans (Nat.le_add_right _ _)⟩
    | cons i t =>
      rw [e₀] at u
      have c := u i List.mem_cons_self
      have m := update_spec h v r c p
      have f : (fun j => ((Vector.ofFn (updateCell k G V i)).get j).out) =
          DLog.RationalCenters.update G V i := by
        funext j
        rw [DLog.FastMatrix.get_ofFn]
        exact (m j).1
      have y : ListCap t b := fun _ g => u _ (List.mem_cons_of_mem _ g)
      have tl : t.reverse.length ≤ N := by
        have bl := congrArg List.length e₀
        rw [List.length_reverse,List.length_cons] at bl
        rw [List.length_reverse]
        omega
      have g := ih h.minor (v.update h c) (by omega) y.reverse tl
      have a : (∑ j, ((Vector.ofFn (updateCell k G V i)).get j).columns) ≤ dotCap N k := by
        simp only [DLog.FastMatrix.get_ofFn]
        exact sum_le (Nat.le_of_succ_le h.rank) (fun j => (m j).2)
      dsimp only
      rw [f]
      refine ⟨g.1,?_⟩
      rw [Nat.succ_mul n (updateCap N k),←Nat.add_assoc (centerBase N k)]
      exact Nat.add_le_add g.2 (Nat.add_le_add_right a _)

theorem center_spec (h : Range G N a e) (q : ListCap z b) (l : z.length ≤ N)
    (p : centerWidth N a e b ≤ k) :
    (centers N k n G 0 z).out = center G z ∧ (centers N k n G 0 z).columns ≤ centerCap N k := by
  obtain ⟨u,v⟩ := centers_spec (d:=0) h (V:=0) (fun _ => Digit.zero _ _)
    (by simpa using h.rank) q l p
  exact ⟨u,v.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.rank) _)⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
