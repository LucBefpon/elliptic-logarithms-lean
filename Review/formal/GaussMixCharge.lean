import Review.formal.GaussBezoutCharge

/-!
# Priced integral pair-column operations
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


theorem fits_abs {z : ℤ} (h : |z| ≤ ((2^k:ℕ):ℤ)) : Fits z.natAbs k := by
  rwa [← Int.natCast_natAbs,Int.ofNat_le] at h

def blend (k : ℕ) (p q x y : ℤ) : Charge ℤ :=
  let r := signed k p x
  let s := signed k q y
  ⟨r.out+s.out,r.columns+s.columns+frameCap (k+k+1)⟩

def blendCap (k : ℕ) := (scanCap k+frameCap k)+(scanCap k+frameCap k)+frameCap (k+k+1)

theorem blend_spec {p q x y : ℤ} (a : Fits p.natAbs k) (b : Fits q.natAbs k)
    (c : Fits x.natAbs k) (d : Fits y.natAbs k) :
    (blend k p q x y).out = p*x+q*y ∧ (blend k p q x y).columns ≤ blendCap k := by
  obtain ⟨g,l⟩ := signed_bound a c
  obtain ⟨h,r⟩ := signed_bound b d
  exact ⟨congrArg₂ (·+·) g h,Nat.add_le_add_right (Nat.add_le_add l r) _⟩

def mixture (k : ℕ) (T : ZMat n) (i j : Fin n) (p q u v : ℤ) : Charge (ZMat n) :=
  let x := Vector.ofFn fun r => blend k p q (T r i) (T r j)
  let y := Vector.ofFn fun r => blend k u v (T r i) (T r j)
  let M := (T.updateCol i (fun r => (x.get r).out)).updateCol j (fun r => (y.get r).out)
  ⟨tabulate M,(∑ r, (x.get r).columns)+(∑ r, (y.get r).columns)⟩

def mixtureCap (N k : ℕ) := N*blendCap k+N*blendCap k

theorem mixture_spec {p q u v : ℤ} (h : ZLimit T (2^k)) (r : n ≤ N)
    (i j : Fin n) (a : Fits p.natAbs k) (b : Fits q.natAbs k)
    (c : Fits u.natAbs k) (d : Fits v.natAbs k) :
    (mixture k T i j p q u v).out = tabulate (Completion.mix T i j p q u v) ∧
    (mixture k T i j p q u v).columns ≤ mixtureCap N k := by
  have x := fun t => blend_spec a b (fits_abs (h t i)) (fits_abs (h t j))
  have y := fun t => blend_spec c d (fits_abs (h t i)) (fits_abs (h t j))
  simp only [mixture,DLog.FastMatrix.get_ofFn]
  refine ⟨?_,Nat.add_le_add (sum_le r (fun t => (x t).2)) (sum_le r (fun t => (y t).2))⟩
  rw [Completion.mix]
  simp only [fun t => (x t).1,fun t => (y t).1]
  rfl

def integrate (k : ℕ) (T : ZMat n) (i j : Fin n) (p q : ℤ) :
    Charge (ℤ × ZMat n) :=
  let z := bezout k p q
  let d := ediv k p z.out.1
  let e := ediv k q z.out.1
  let t := mixture k T i j d.out e.out (-z.out.2.2) z.out.2.1
  ⟨(z.out.1,t.out),z.columns+d.columns+e.columns+t.columns⟩

def integrateCap (N k : ℕ) :=
  bezoutCap k+(scanCap k+frameCap k)+(scanCap k+frameCap k)+mixtureCap N k

theorem integrate_spec {p q : ℤ} (h : ZLimit T (2^k)) (r : n ≤ N)
    (i j : Fin n) (a : |p| ≤ ((2^k:ℕ):ℤ)) (b : |q| ≤ ((2^k:ℕ):ℤ)) (g : q ≠ 0) :
    let z := Int.gcd p q
    (integrate k T i j p q).out = ((z:ℤ),tabulate (Completion.mix T i j (p/z) (q/z)
      (-Int.gcdB p q) (Int.gcdA p q))) ∧
    (integrate k T i j p q).columns ≤ integrateCap N k := by
  have a₀ := fits_abs a
  have b₀ := fits_abs b
  have t : Fits (Int.gcd p q) k := Int.ofNat_le.mp ((gcd_size p g).trans b)
  have w : 0 < Int.gcd p q := Nat.pos_of_ne_zero (fun z => g (Int.gcd_eq_zero_iff.mp z).2)
  obtain ⟨z,c⟩ := bezout_spec a₀ b₀
  obtain ⟨x,e⟩ := ediv_bound a₀ t w
  obtain ⟨y,l⟩ := ediv_bound b₀ t w
  obtain ⟨m,n⟩ := gcd_limit a b (Nat.two_pow_pos k)
  obtain ⟨u,v⟩ := mixture_spec h r i j (fits_abs (div_limit a (Int.gcd p q)))
    (fits_abs (div_limit b (Int.gcd p q))) (fits_abs (z:=-Int.gcdB p q) (by rwa [abs_neg]))
    (fits_abs m)
  simp only [integrate,z,x,y,u,true_and]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c e) l) v

end ECDLP.Gauss.Quotient.Recursion.Binary
