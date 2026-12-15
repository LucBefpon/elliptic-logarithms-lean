import Review.formal.LaurentWord

/-!
# The rectangular words for an odd multiplication quotient
All signed formulas are defined on the whole integer lattice. Only the
exponent of the nome needs a nonnegative range on the actual box.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open ECDLP.Tate Finset

variable {I R : Type} [CommRing R]

def odd (p : I → ℤ) (m : ℕ) (n s u : ℤ) : Word I :=
  diag p (4*Cubic.g m) + shift p (2*(1-((2*m+1:ℕ):ℤ))) +
  word n s (fun i => p i*(4*u)) 0

def center (p : I → ℤ) (m e : ℕ) (t : Slots) : Word I :=
  let l := t 0 + t 1 + (e:ℤ)
  odd p m (tri (-l)) l (((2*m+1:ℕ):ℤ)*(t 0 - t 1)+t 2)

def side (p : I → ℤ) (m : ℕ) (neg : Bool) (t : Slots) : Word I :=
  let r := t 1+1
  let v := ((2*m+1:ℕ):ℤ)*t 0
  odd p m ((tri (t 0):ℤ) + (tri (-r):ℤ) + r*t 2) (t 0 + r)
    (if neg then v-t 2-1 else v+t 2)

theorem center_integral (p : I → ℤ) (m e : ℕ) (t : Slots) : integral (center p m e t) := by
  change 0 ≤ 0+0+(tri (-(t 0 + t 1 + (e:ℤ))):ℤ)
  omega

theorem side_integral (p : I → ℤ) (m H : ℕ) (neg : Bool) (t : Slots)
    (h : t ∈ (Rect.side H).points) : integral (side p m neg t) := by
  rw [Rect.points,Poisson.box,Fintype.mem_piFinset] at h
  have a := h 1
  have b := h 2
  simp [Rect.side,Poisson.strip] at a b
  change 0 ≤ 0+0+((tri (t 0):ℤ)+(tri (-(t 1+1)):ℤ)+(t 1+1)*t 2)
  have := mul_nonneg (show 0 ≤ t 1+1 by omega) (show 0 ≤ t 2 by omega)
  omega

variable [Fintype I] (t : Tate.Trunc R) (U : I → Tate.Char R) (X : I → I → Tate.Char R)

def common (p : I → ℤ) (m : ℕ) :=
  Lattice.diagonal X p ^ (4*Cubic.g m) *
    Lattice.monomial U p (2*(1-((2*m+1:ℕ):ℤ)))

theorem odd_term (p : I → ℤ) (m n : ℕ) (s u : ℤ) :
    (datum t U X).term (odd p m n s u) =
    common U X p m * (eps s * t.q^n * (Lattice.monomial U p).scale 4 u) := by
  have a : integral (diag p (4*Cubic.g m)) := le_refl _
  have b : integral (shift p (2*(1-((2*m+1:ℕ):ℤ)))) := le_refl _
  have c : integral (word n s (fun i => p i*(4*u)) 0) := Int.natCast_nonneg n
  rw [odd,Values.add (ha := integral_add a b) (hb := c),
    Values.add (ha := a) (hb := b),diag_term,shift_term]
  unfold common
  congr 1
  simp only [Values.term,datum,order,word,Pi.zero_apply,Int.toNat_natCast,
    Char.zero,prod_const_one,mul_one,Lattice.monomial,Char.scale]
  rw [mul_comm (t.q^n)]
  rfl

theorem center_term (p : I → ℤ) (m e i j k : ℕ) :
    (datum t U X).term (center p m e ![i,j,k,0]) =
    common U X p m * t.centralTerm ((Lattice.monomial U p).scale 4)
      (2*m+1) (i+j+e) ((i:ℤ)-j) k := by
  simp only [center,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,←Int.natCast_add,tri_neg_nat,odd_term,Tate.Trunc.centralTerm]

theorem side_term (p : I → ℤ) (m i j : ℕ) (a : ℤ) :
    (datum t U X).term (side p m false ![a,i,j,0]) -
    (datum t U X).term (side p m true ![a,i,j,0]) =
    common U X p m * t.sideTerm ((Lattice.monomial U p).scale 4) (2*m+1) a i j := by
  have er : (i:ℤ)+1 = ((i+1:ℕ):ℤ) := by omega
  simp only [side,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,er,tri_neg_nat,←Int.natCast_mul,←Int.natCast_add,
    Bool.false_eq_true,ite_false,ite_true,odd_term,parity,Tate.Trunc.sideTerm]
  ring

theorem center_sum (p : I → ℤ) (m e : ℕ) :
    ∑ v ∈ (Rect.center t.H (2*m+1)).points, (datum t U X).term (center p m e v) =
    common U X p m * t.centralBox ((Lattice.monomial U p).scale 4) (2*m+1) e := by
  rw [Rect.sum_center]
  simp only [Tate.Trunc.centralBox,rectangle,Tate.Trunc.centralRow,total_eq,Finset.mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [←center_term]
  have cast {n : ℕ} (x : ℤ) (hx : x ∈ unsigned n) : (x.toNat:ℤ) = x :=
    Int.toNat_of_nonneg (mem_Ico.mp hx).1
  rw [cast _ hi,cast _ hj,cast _ hk]

theorem side_sum (p : I → ℤ) (m : ℕ) :
    (∑ v ∈ (Rect.side t.H).points, (datum t U X).term (side p m false v)) -
    (∑ v ∈ (Rect.side t.H).points, (datum t U X).term (side p m true v)) =
    common U X p m * t.sideBoxes ((Lattice.monomial U p).scale 4) (2*m+1) := by
  rw [←Finset.sum_sub_distrib,Rect.sum_side]
  simp only [Tate.Trunc.sideBoxes,sym_eq,total_eq,Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [←side_term]
  rw [Int.toNat_of_nonneg (mem_Ico.mp hi).1,Int.toNat_of_nonneg (mem_Ico.mp hj).1]

end ECDLP.Laurent
