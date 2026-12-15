import Review.formal.GaussWeightsCharge

/-!
# Exact binary interval endpoints and residual amounts

This covers all interval computations, even the empty or negative-energy
branches. A center numerator can have either sign. The integer division
below rounds down on both signs as required by the imported traversal.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalCenters (minor blockCenter blockSq)
variable {G : QMat n} {V : QV n} {z : List ℤ}

variable {r : ℕ} {c q E : ℚ} {i : ℤ}


def expand (r : ℕ) := 4*r+2
def expressionWidth (r : ℕ) := expand (expand (expand r))

theorem expand_one (r : ℕ) : r + 1 ≤ expand r := by unfold expand; omega

theorem expand_le (r : ℕ) : r ≤ expand r := (Nat.le_succ _).trans (expand_one _)

theorem Sized.digit (h : Sized u r) : Digit u r r := Digit.of_size h.symm

theorem Sized.mul (h : Sized u r) (g : Sized v r) : Sized (u*v) (expand r) :=
  (sized (h.digit.mul g.digit)).up (by unfold expand; omega)

theorem Sized.sub (h : Sized u r) (g : Sized v r) : Sized (u-v) (expand r) :=
  (sized (h.digit.sub g.digit)).up (by unfold expand; omega)

theorem Sized.div (h : Sized u r) (g : Sized v r) : Sized (u/v) (expand r) := by
  rw [div_eq_mul_inv]
  exact h.mul g.inv

theorem Sized.sq (h : Sized u r) : Sized (u^2) (expand r) := by
  rw [pow_two]
  exact h.mul h

theorem Sized.den (h : Sized u r) : Sized (u.den:ℚ) r := by
  have w : Digit (u.den:ℚ) r 0 := by
    simpa using Digit.int (z:=(u.den:ℤ)) (a:=r) (by
      rw [abs_of_nonneg (Int.natCast_nonneg _),Int.ofNat_le]; exact h.2)
  simpa using sized w

theorem Sized.root (h : Sized u r) : Fits (Nat.sqrt ⌊u⌋₊) r :=
  h.digit.floor.down (Nat.sqrt_le_self _)

theorem Sized.of_int (p : |i| ≤ ((2^r:ℕ):ℤ)) : Sized (i:ℚ) r := by
  simpa using sized (Digit.int p)

theorem expression_le (p : expressionWidth r ≤ k) :
    r ≤ k ∧ expand r ≤ k ∧ expand (expand r) ≤ k ∧ expand (expand r)+1 ≤ k := by
  have l := (expand_one (expand (expand r))).trans p
  have u := (expand_le (expand r)).trans ((Nat.le_succ _).trans l)
  exact ⟨(expand_le r).trans u,u,(Nat.le_succ _).trans l,l⟩

def scaleEnergy (k : ℕ) (c q E : ℚ) : Charge ℚ :=
  let v := quotient k E q
  let d := product k c.den c.den
  let y := product k (value v) (value d)
  ⟨value y,v.columns+d.columns+y.columns⟩

def scaleCap (k : ℕ) := rationalCap k+frameCap k+rationalCap k+rationalCap k

theorem scale_spec (h : Sized c r) (g : Sized q r) (v : Sized E r)
    (p : expressionWidth r ≤ k) :
    (scaleEnergy k c q E).out = E/q*(c.den:ℚ)^2 ∧
    (scaleEnergy k c q E).columns ≤ scaleCap k ∧
    Sized (E/q*(c.den:ℚ)^2) (expand (expand r)) := by
  obtain ⟨w,x,_,_⟩ := expression_le p
  obtain ⟨u,a⟩ := quotient_bound (v.up w) (g.up w)
  obtain ⟨f,b⟩ := product_bound (h.den.up w) (h.den.up w)
  obtain ⟨y,t⟩ := product_bound ((v.div g).up x) ((h.den.mul h.den).up x)
  simp only [scaleEnergy,value_eq u,value_eq f,value_eq y,pow_two,true_and]
  exact ⟨Nat.add_le_add (Nat.add_le_add a b) t,(v.div g).mul (h.den.mul h.den)⟩

def interval (k : ℕ) (c q E : ℚ) : Charge (ℤ × ℕ) :=
  if E < 0 then ⟨(0,0),frameCap k⟩ else
    let x := scaleEnergy k c q E
    let r := floorRoot k x.out
    let lo := ediv k ((r.out:ℤ)-c.num) c.den
    let hi := ediv k ((r.out:ℤ)+c.num) c.den
    ⟨(-lo.out,(hi.out+1-(-lo.out)).toNat),
      x.columns+r.columns+lo.columns+hi.columns+4*frameCap k⟩

def intervalCap (k : ℕ) := scaleCap k+(scanCap k+frameCap k+scanCap k+frameCap k)+
  (scanCap k+frameCap k)+(scanCap k+frameCap k)+4*frameCap k

theorem interval_spec (h : Sized c r) (g : Sized q r) (v : Sized E r)
    (p : expressionWidth r ≤ k) :
    (interval k c q E).out = DLog.GramShortest.bounds c q E ∧
    (interval k c q E).columns ≤ intervalCap k := by
  obtain ⟨w,_,u,t⟩ := expression_le p
  obtain ⟨x,l,s⟩ := scale_spec h g v p
  obtain ⟨z,m⟩ := floorRoot_bound (s.up u)
  let b := Nat.sqrt ⌊E/q*(c.den:ℚ)^2⌋₊
  have a : Fits (b+c.num.natAbs) k := by
    apply Fits.up _ t
    rw [Fits,pow_succ,mul_two]
    exact Nat.add_le_add s.root (h.1.up ((expand_le r).trans (expand_le _)))
  have d := h.2.up w
  have lo := ediv_bound (a.down (by rw [← Int.natAbs_natCast b]; exact Int.natAbs_sub_le _ _)) d c.den_pos
    (m := (b:ℤ)-c.num)
  have hi := ediv_bound (a.down (by rw [← Int.natAbs_natCast b]; exact Int.natAbs_add_le _ _)) d c.den_pos
    (m := (b:ℤ)+c.num)
  rw [interval,DLog.GramShortest.bounds]
  split
  · exact ⟨rfl,by dsimp only; unfold intervalCap; omega⟩
  · simp only [x,z]
    refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l m) lo.2) hi.2) _⟩
    rw [lo.1,hi.1]

end ECDLP.Gauss.Quotient.Recursion.Binary
