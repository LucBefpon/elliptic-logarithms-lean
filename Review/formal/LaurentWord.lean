import Review.formal.LaurentRange
import Review.formal.TateAux

/-!
# An additive record of all exponents in one summand
There is one entry for the nome, one for the parity character, one for
each argument and one for each ordered pair of normalization indices.
The nome exponent is required to be nonnegative on the box only.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open ECDLP.Tate Finset

abbrev Key (I : Type) := Bool ⊕ I ⊕ (I × I)
abbrev Word (I : Type) := Key I → ℤ

variable {I J R : Type} [CommRing R]

def word (n s : ℤ) (v : I → ℤ) (b : I → I → ℤ) : Word I
  | .inl false => n
  | .inl true => s
  | .inr (.inl i) => v i
  | .inr (.inr (i,j)) => b i j

def order (e : Word I) := e (.inl false)

def integral (e : Word I) := 0 ≤ order e

structure Values (I R : Type) [CommRing R] where
  q : R
  U : I → Tate.Char R
  X : I → I → Tate.Char R

theorem parity (a b : ℤ) : (eps (a+b) : R) = eps a * eps b := by
  unfold eps
  split <;> split <;> split <;> first | omega | ring

variable [Fintype I]

namespace Values
variable (v : Values I R)

def term (e : Word I) : R :=
  v.q^(order e).toNat * eps (e (.inl true)) *
  (∏ i, v.U i (e (.inr (.inl i)))) * ∏ i, ∏ j, v.X i j (e (.inr (.inr (i,j))))

theorem add {a b : Word I} (ha : integral a) (hb : integral b) :
    v.term (a+b) = v.term a * v.term b := by
  unfold integral order at ha hb
  simp only [term,order,Pi.add_apply,Int.toNat_add ha hb,pow_add,parity,Tate.Char.add,
    prod_mul_distrib]
  ring

theorem zero : v.term 0 = 1 := by
  simp [term,order,Tate.Char.zero,eps_zero]

theorem sum {s : Finset J} (f : J → Word I) (h : ∀ i ∈ s, integral (f i)) :
    v.term (∑ i ∈ s, f i) = ∏ i ∈ s, v.term (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.zero]
  | @insert a s ha ih =>
    have t (i) (hi : i ∈ s) := h i (mem_insert_of_mem hi)
    have u : integral (∑ i ∈ s, f i) := by
      unfold integral order
      rw [Finset.sum_apply]
      exact sum_nonneg t
    rw [sum_insert ha,prod_insert ha,v.add (h _ (mem_insert_self ..)) u,ih t]

end Values

def diag (p : I → ℤ) (k : ℕ) : Word I := word 0 0 0 fun i j => (k:ℤ)*(p i*p j)

def shift (p : I → ℤ) (k : ℤ) : Word I := word 0 0 (fun i => p i*k) 0

def half (p : I → ℤ) (a : ℤ) : Word I :=
  word (tri a) a (fun i => p i * (2*(2*a-1))) 0

omit [Fintype I] in
theorem order_diag (p : I → ℤ) (k : ℕ) : order (diag p k) = 0 := rfl
omit [Fintype I] in
theorem order_half (p : I → ℤ) (a : ℤ) : order (half p a) = tri a := rfl
omit [Fintype I] in
theorem order_add (a b : Word I) : order (a+b) = order a + order b := rfl
omit [Fintype I] in
theorem integral_add {a b : Word I} (ha : integral a) (hb : integral b) : integral (a+b) :=
  add_nonneg ha hb

omit [Fintype I] in
theorem char_mul (u : Tate.Char R) (a : ℤ) (n : ℕ) : u ((n:ℤ)*a) = u a ^ n := by
  induction n with
  | zero => simp [Char.zero]
  | succ n ih =>
    rw [Int.natCast_add,Int.natCast_one,add_mul,one_mul,u.add,ih,pow_succ]

def datum (t : Tate.Trunc R) (U : I → Tate.Char R) (X : I → I → Tate.Char R) : Values I R :=
  ⟨t.q,U,X⟩

variable (t : Tate.Trunc R) (U : I → Tate.Char R) (X : I → I → Tate.Char R)

theorem diag_term (p : I → ℤ) (k : ℕ) :
    (datum t U X).term (diag p k) = Lattice.diagonal X p ^ k := by
  simp only [datum,Values.term,diag,order,word,Pi.zero_apply,Int.toNat_zero,pow_zero,
    eps_zero,Char.zero,prod_const_one,one_mul,char_mul,Lattice.diagonal,Lattice.bilinear,
    ←Finset.prod_pow]

theorem shift_term (p : I → ℤ) (k : ℤ) :
    (datum t U X).term (shift p k) = Lattice.monomial U p k := by
  simp only [datum,Values.term,shift,order,word,Pi.zero_apply,Int.toNat_zero,pow_zero,
    eps_zero,Char.zero,prod_const_one,one_mul,mul_one,Lattice.monomial]

theorem half_term (p : I → ℤ) (a : ℤ) :
    (datum t U X).term (half p a) = t.halfTerm ((Lattice.monomial U p).scale 2) a := by
  simp only [datum,Values.term,half,order,word,Pi.zero_apply,Int.toNat_natCast,
    Char.zero,prod_const_one,mul_one,Lattice.monomial,Tate.Trunc.halfTerm,Char.scale]
  push_cast
  ring

end ECDLP.Laurent
