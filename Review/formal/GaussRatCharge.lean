import Review.formal.GaussColumnCharge

/-!
# Addition, multiplication, division and normalized fractions

The two product scans in a cross sum, the denominator product, exact
gcd and final quotient scans are all charged. Every result is compared
to the reduced numerator and denominator of the imported rational
operation. Variable precision is allowed. A bound k refers to integers
of magnitude at most 2^k, including their endpoints.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}


variable {m n : ℤ} {u v : ℚ}

def pair (u : ℚ) : ℤ × ℕ := (u.num,u.den)

def signed (k : ℕ) (m n : ℤ) : Charge ℤ :=
  let r := times (k+1) m.natAbs n.natAbs
  ⟨m.sign * n.sign * (r.out:ℤ),r.columns+frameCap k⟩

theorem signed_bound (h : Fits m.natAbs k) (g : Fits n.natAbs k) :
    (signed k m n).out = m*n ∧ (signed k m n).columns ≤ scanCap k+frameCap k := by
  obtain ⟨r,c⟩ := times_bound h g
  refine ⟨?_,Nat.add_le_add_right c _⟩
  rw [signed]
  dsimp only
  rw [r,Int.natCast_mul,mul_mul_mul_comm,Int.sign_mul_natAbs,Int.sign_mul_natAbs]

def normalize (k : ℕ) (m : ℤ) (d : ℕ) : Charge (ℤ × ℕ) :=
  let g := gcd k (2*k+2) m.natAbs d
  let z := divide (k+1) m.natAbs g.out
  let w := divide (k+1) d g.out
  ⟨(m.sign * (z.out.1:ℤ),w.out.1), g.columns+z.columns+w.columns+frameCap k⟩

def normCap (k : ℕ) := gcdCap k+scanCap k+scanCap k+frameCap k

theorem normalize_bound (h : Fits m.natAbs k) (g : Fits d k) (p : 0 < d) :
    (normalize k m d).out = pair (Rat.normalize m d p.ne') ∧
    (normalize k m d).columns ≤ normCap k := by
  obtain ⟨q,c⟩ := gcd_bound h g
  have l := Nat.gcd_pos_of_pos_right m.natAbs p
  have f := g.down (Nat.le_of_dvd p (Nat.gcd_dvd_right m.natAbs d))
  obtain ⟨e₁,a⟩ := divide_bound h f l
  obtain ⟨e₂,b⟩ := divide_bound g f l
  have dvd := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m.natAbs d)
  simp only [normalize,q,e₁,e₂,pair,Rat.normalize_eq,Int.natCast_ediv,
    ← Int.mul_ediv_assoc _ dvd,Int.sign_mul_natAbs,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c a) b) _

def plus (k : ℕ) (u v : ℚ) : Charge (ℤ × ℕ) :=
  let x := signed k u.num v.den
  let y := signed k v.num u.den
  let d := times (k+1) u.den v.den
  let z := normalize (k+k+1) (x.out+y.out) d.out
  ⟨z.out,x.columns+y.columns+d.columns+z.columns+frameCap (k+k+1)⟩

def product (k : ℕ) (u v : ℚ) : Charge (ℤ × ℕ) :=
  let x := signed k u.num v.num
  let d := times (k+1) u.den v.den
  let z := normalize (k+k+1) x.out d.out
  ⟨z.out,x.columns+d.columns+z.columns+frameCap (k+k+1)⟩

def rationalCap (k : ℕ) := (scanCap k+frameCap k)+(scanCap k+frameCap k)+scanCap k+
  normCap (k+k+1)+frameCap (k+k+1)

def Sized (u : ℚ) (k : ℕ) : Prop := Fits u.num.natAbs k ∧ Fits u.den k

theorem sized (h : Digit u a b) : Sized u (b+a) := h.sizes.symm

theorem Sized.inv (h : Sized u k) : Sized u⁻¹ k := by
  by_cases z : u = 0
  · rw [z,_root_.inv_zero]
    rwa [← z]
  have g : Ambient.Size u (2^k) := h.symm
  exact (g.inv z).symm

theorem Sized.num_den (h : Sized u k) (g : Sized v k) :
    Fits (u.num*(v.den:ℤ)).natAbs (k+k) := by
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact h.1.mul g.2

theorem Sized.cross (h : Sized u k) (g : Sized v k) :
    Fits (u.num*(v.den:ℤ)+v.num*(u.den:ℤ)).natAbs (k+k+1) := by
  rw [Fits,pow_succ,mul_two]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h.num_den g) (g.num_den h))

theorem plus_bound (h : Sized u k) (g : Sized v k) :
    (plus k u v).out = pair (u+v) ∧ (plus k u v).columns ≤ rationalCap k := by
  have hu : Fits (u.den:ℤ).natAbs k := by rw [Int.natAbs_natCast]; exact h.2
  have hv : Fits (v.den:ℤ).natAbs k := by rw [Int.natAbs_natCast]; exact g.2
  obtain ⟨q,a⟩ := signed_bound h.1 hv
  obtain ⟨r,b⟩ := signed_bound g.1 hu
  obtain ⟨s,c⟩ := times_bound h.2 g.2
  have hd := (h.2.mul g.2).up (Nat.le_succ _)
  obtain ⟨z,l⟩ := normalize_bound (h.cross g) hd (Nat.mul_pos u.den_pos v.den_pos)
  simp only [plus,q,r,s,z,Rat.add_def,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) l) _

theorem product_bound (h : Sized u k) (g : Sized v k) :
    (product k u v).out = pair (u*v) ∧ (product k u v).columns ≤ rationalCap k := by
  obtain ⟨q,a⟩ := signed_bound h.1 g.1
  obtain ⟨s,c⟩ := times_bound h.2 g.2
  have hn : Fits (u.num*v.num).natAbs (k+k+1) := by
    rw [Int.natAbs_mul]
    exact (h.1.mul g.1).up (Nat.le_succ _)
  have hd := (h.2.mul g.2).up (Nat.le_succ _)
  obtain ⟨z,l⟩ := normalize_bound hn hd (Nat.mul_pos u.den_pos v.den_pos)
  simp only [product,q,s,z,Rat.mul_def,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (a.trans (Nat.le_add_right _ _)) c) l) _

def quotient (k : ℕ) (u v : ℚ) : Charge (ℤ × ℕ) :=
  let z := product k u v⁻¹
  ⟨z.out,z.columns+frameCap k⟩

theorem quotient_bound (h : Sized u k) (g : Sized v k) :
    (quotient k u v).out = pair (u/v) ∧ (quotient k u v).columns ≤ rationalCap k+frameCap k := by
  obtain ⟨p,c⟩ := product_bound h g.inv
  rw [div_eq_mul_inv]
  exact ⟨p,Nat.add_le_add_right c _⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
