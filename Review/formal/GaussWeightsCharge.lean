import Review.formal.GaussCenterCharge

/-!
# Search weights, squared norms and incumbent comparisons

This program charges for an inverse at every leading block and for two
norms at a leaf. It still compares against the current original incumbent
on ties. All norms are computed in the original basis order.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalCenters (minor blockCenter blockSq)
variable {G : QMat n} {V : QV n} {z : List ℤ}


open DLog.GramShortest (normSq vector consider)
variable {y : List ℤ}

theorem Sized.one (k : ℕ) : Sized 1 k := by
  have g := Nat.two_pow_pos k
  exact ⟨by rw [Rat.num_one,Int.natAbs_one]; exact g,by rw [Rat.den_one]; exact g⟩

def weightWidth (N a e : ℕ) := max (elimWidth N a e) (squareBits N a e)
def weightCap (N k : ℕ) := N*(invCap N k+(rationalCap k+frameCap k))

def weights (k : ℕ) : (n : ℕ) → QMat n → Charge (List ℚ)
  | 0,_ => ⟨[],0⟩
  | n+1,G =>
    let v := inverse k (n+1) G
    let last := Fin.last n
    let q := quotient k 1 (read v.1 last last)
    let z := weights k n (minor G)
    ⟨value q :: z.out,z.columns+(v.2+q.columns)⟩

theorem weights_spec (h : Range G N a e) (p : weightWidth N a e ≤ k) :
    (weights k n G).out = blockSq G ∧
    (weights k n G).columns ≤ n*(invCap N k+(rationalCap k+frameCap k)) := by
  induction n with
  | zero => simp [weights,blockSq]
  | succ n ih =>
    obtain ⟨u,c⟩ := inverse_spec h ((le_max_left _ _).trans p)
    have f : squareBits N a e ≤ k := (le_max_right _ _).trans p
    obtain ⟨m,t⟩ := quotient_bound (Sized.one k)
      ((sized (h.inverse (Fin.last n) (Fin.last n))).up f)
    obtain ⟨q,z⟩ := ih h.minor
    simp only [weights,u,q,value_eq m,one_div,blockSq,true_and]
    rw [Nat.succ_mul n]
    exact Nat.add_le_add z (Nat.add_le_add c t)

def asVec (n : ℕ) (z : List ℤ) : QV n := fun i => (vector n z i:ℚ)

def normWidth (N a e b : ℕ) :=
  max (dotWidth N a e b 0) (dotWidth N b 0 (a+b+N) (e*N))

def normCapVec (N k : ℕ) := N*dotCap N k+dotCap N k

def chargeNorm (k : ℕ) (G : QMat n) (z : List ℤ) : Charge ℚ :=
  let x := Vector.ofFn (asVec n z)
  let v := Vector.ofFn fun i => inner k (G i) x.get (List.finRange n)
  let r := inner k x.get (fun i => (v.get i).out) (List.finRange n)
  ⟨r.out,(∑ i, (v.get i).columns)+r.columns⟩

theorem norm_spec (h : Range G N a e) (l : ListCap z b) (p : normWidth N a e b ≤ k) :
    (chargeNorm k G z).out = normSq G (vector n z) ∧
    (chargeNorm k G z).columns ≤ normCapVec N k := by
  have q : ∀ i, Digit (asVec n z i) b 0 := fun i => Digit.int (l.vector i)
  have v (i : Fin n) := filled (h.digit i) q h.rank ((le_max_left _ _).trans p)
  have t (i : Fin n) : Digit ((G i) ⬝ᵥ asVec n z) (a+b+N) (e*N) := by
    have u := Digit.total _ h.rank (fun j => (h.digit i j).mul (q j))
    rw [Nat.add_zero] at u
    exact u
  obtain ⟨r,c⟩ := filled q t h.rank ((le_max_right _ _).trans p)
  have u : (Vector.ofFn (asVec n z)).get = asVec n z := by funext i; simp
  simp only [chargeNorm,u,DLog.FastMatrix.get_ofFn,fun i => (v i).1]
  exact ⟨r,Nat.add_le_add (sum_le h.rank (fun i => (v i).2)) c⟩

def leafWidth (N a e b : ℕ) := max (normWidth N a e b) (e*N*N+(b+(a+b+N)+N))
def leafCap (N k : ℕ) := normCapVec N k+normCapVec N k+lessCap k+(N+1)*frameCap k

def leaf (N k : ℕ) (G : QMat n) (z y : List ℤ) : Charge (List ℤ) :=
  let x := chargeNorm k G z
  let u := chargeNorm k G y
  let p := less k x.out u.out
  ⟨if vector n z ≠ 0 ∧ p.out then z else y,
    x.columns+u.columns+p.columns+(N+1)*frameCap k⟩

theorem leaf_spec (h : Range G N a e) (l : ListCap z b) (q : ListCap y b)
    (p : leafWidth N a e b ≤ k) : (leaf N k G z y).out = consider G z y ∧
    (leaf N k G z y).columns ≤ leafCap N k := by
  have a : normWidth N a e b ≤ k := (le_max_left _ _).trans p
  have b := (le_max_right _ _).trans p
  obtain ⟨m,t⟩ := norm_spec h l a
  obtain ⟨v,w⟩ := norm_spec h q a
  obtain ⟨u,c⟩ := less_bound ((sized (h.norm l)).up b) ((sized (h.norm q)).up b)
  simp only [leaf,m,v,u,decide_eq_true_eq,consider,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t w) c) _

end ECDLP.Gauss.Quotient.Recursion.Binary
