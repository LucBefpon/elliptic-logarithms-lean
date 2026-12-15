import Review.formal.GaussBuild

/-!
# A common denominator invariant for all integral mixed minors

The usual entrywise denominator bound would square after every
projection. Instead keep the same denominator D for each column and
a single factor L for the entire minor. The latter factor can change
only once per pivot, independently of the size of the change of basis.
-/
namespace ECDLP.Gauss.Quotient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {k m D L : ℕ}


def Whole (x : ℚ) : Prop := ∃ z : ℤ, x = (z:ℚ)

theorem Whole.mul {x y : ℚ} (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,(Int.cast_mul _ _).symm⟩

theorem Whole.nat (z : ℕ) : Whole (z:ℚ) := ⟨z,by simp⟩

theorem Whole.positive {x : ℚ} (h : Whole x) (hx : 0 < x) :
    ∃ z : ℕ, 0 < z ∧ x = (z:ℚ) := by
  obtain ⟨a,rfl⟩ := h
  have hp : 0 < a := by exact_mod_cast hx
  exact ⟨a.toNat,by omega,by exact_mod_cast (Int.toNat_of_nonneg hp.le).symm⟩

theorem Whole.one_le {x : ℚ} (h : Whole x) (hx : 0 < x) : 1 ≤ x := by
  obtain ⟨z,hz,rfl⟩ := h.positive hx
  exact_mod_cast hz

def liftQ (X : Columns n k) : QCols n k := X.map (Int.castRingHom ℚ)

theorem liftQ_mul (X : Columns n m) (Y : Columns m k) :
    liftQ (X*Y) = liftQ X * liftQ Y := Matrix.map_mul

theorem liftQ_transpose (X : Columns n k) : liftQ Xᵀ = (liftQ X)ᵀ := rfl

theorem liftQ_one : liftQ (1 : ZMat n) = 1 := map_one asQ

def mixed (G : QMat n) (X Y : Columns n k) : QMat k := (liftQ X)ᵀ * G * liftQ Y

theorem mixed_entry (G : QMat n) (X Y : Columns n k) (i j : Fin k) :
    mixed G X Y i j = ratVec (X.col i) ⬝ᵥ G *ᵥ ratVec (Y.col j) := by
  rw [mixed, Matrix.mul_assoc]
  rfl

def Clears (D : ℕ) (G : QCols n k) : Prop := ∀ i j, Whole ((D:ℚ)*G i j)

theorem Clears.matrix {G : QCols n k} (h : Clears D G) :
    ∃ X : Columns n k, (D:ℚ) • G = liftQ X := by
  unfold Clears Whole at h
  choose x hx using h
  exact ⟨Matrix.of x, by ext i j; exact hx i j⟩

theorem Clears.of_matrix {G : QCols n k} {X : Columns n k}
    (h : (D:ℚ) • G = liftQ X) : Clears D G :=
  fun i j => ⟨X i j, congrArg (fun A : QCols n k => A i j) h⟩

theorem Clears.mul {A : QCols n m} {B : QCols m k} (ha : Clears D A) (hb : Clears L B) :
    Clears (D*L) (A*B) := by
  obtain ⟨X,hx⟩ := ha.matrix
  obtain ⟨Y,hy⟩ := hb.matrix
  apply Clears.of_matrix (X:=X*Y)
  rw [liftQ_mul,← hx,← hy,Matrix.smul_mul, Matrix.mul_smul,smul_smul,Nat.cast_mul]

theorem Clears.transpose {A : QCols n k} (ha : Clears D A) : Clears D Aᵀ :=
  fun i j => ha j i

def Volume (G : QMat n) (D L : ℕ) : Prop :=
  ∀ k (X Y : Columns n k), Whole ((L:ℚ)*D^k*(mixed G X Y).det)

theorem Clears.volume {G : QMat n} (h : Clears D G) : Volume G D 1 := by
  obtain ⟨A,ha⟩ := h.matrix
  intro k X Y
  have e : (D:ℚ) • mixed G X Y = liftQ (Xᵀ*A*Y) := by
    rw [liftQ_mul,liftQ_mul,liftQ_transpose,← ha,Matrix.mul_smul, Matrix.smul_mul]
    rfl
  refine ⟨(Xᵀ*A*Y).det,?_⟩
  have he := det_smul (mixed G X Y) (D:ℚ)
  rw [Fintype.card_fin] at he
  rw [Nat.cast_one,one_mul,← he,e]
  exact ((Int.castRingHom ℚ).map_det _).symm

theorem Volume.turn {s : State n} (h : Volume s.G D L) (U : ZMat n) :
    Volume (s.turn U).G D L := by
  intro k X Y
  have e : mixed (s.turn U).G X Y = mixed s.G (U*X) (U*Y) := by
    simp only [mixed,State.turn_G,liftQ_mul,transpose_mul,Matrix.mul_assoc]
    rfl
  rw [e]
  exact h k _ _

theorem Volume.det {G : QMat n} (h : Volume G D L) : Whole ((L:ℚ)*D^n*G.det) := by
  simpa only [mixed,liftQ_one,transpose_one,Matrix.one_mul,Matrix.mul_one] using h n 1 1

def units (f : Fin k → Fin n) : Columns n k :=
  (Matrix.of fun i => Pi.single (f i) (1 : ℤ))ᵀ

theorem unit_col (f : Fin k → Fin n) (i : Fin k) :
    ratVec ((units f).col i) = Pi.single (f i) 1 := by
  funext j
  change (((Pi.single (f i) 1 : Fin n → ℤ) j):ℚ) = _
  simp [Pi.single_apply]

theorem unit_mixed (G : QMat n) (f g : Fin k → Fin n) :
    mixed G (units f) (units g) = G.submatrix f g := by
  ext i j
  rw [mixed_entry,unit_col,unit_col,single_dotProduct,mulVec_single_one,one_mul]
  rfl

theorem Volume.clears {G : QMat n} (h : Volume G D L) : Clears (L*D) G := by
  intro i j
  have e := h 1 (units fun _ => i) (units fun _ => j)
  rw [unit_mixed,det_fin_one,submatrix_apply,pow_one] at e
  rw [Nat.cast_mul]
  exact e

end ECDLP.Gauss.Quotient
