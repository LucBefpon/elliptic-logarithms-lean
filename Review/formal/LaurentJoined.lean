import Review.formal.LaurentWord

/-!
# A signed product and a doubled denominator
The four half-series indices vary independently, including at zeros of
the cleared expression.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open ECDLP.Tate Finset

variable {I R : Type} [CommRing R]

def joined (g v w : I → ℤ) (s : Slots) : Word I :=
  (diag g 2 + diag v 2 + diag w 4) +
  ((half v (s 0) + half g (s 1)) + (half w (s 2) + half w (s 3)))

theorem half_ok (p : I → ℤ) (a : ℤ) : integral (half p a) := Int.natCast_nonneg _

theorem diag_ok (p : I → ℤ) (k : ℕ) : integral (diag p k) := le_refl _

theorem joined_integral (g v w : I → ℤ) (s : Slots) : integral (joined g v w s) :=
  integral_add (integral_add (integral_add (diag_ok ..) (diag_ok ..)) (diag_ok ..))
    (integral_add (integral_add (half_ok ..) (half_ok ..)) (integral_add (half_ok ..) (half_ok ..)))

variable [Fintype I] (t : Tate.Trunc R) (U : I → Tate.Char R) (X : I → I → Tate.Char R)

theorem joined_term (g v w : I → ℤ) (s : Slots) :
    (datum t U X).term (joined g v w s) =
    (Lattice.diagonal X g ^ 2 * Lattice.diagonal X v ^ 2 * Lattice.diagonal X w ^ 4) *
    ((t.halfTerm ((Lattice.monomial U v).scale 2) (s 0) *
      t.halfTerm ((Lattice.monomial U g).scale 2) (s 1)) *
     (t.halfTerm ((Lattice.monomial U w).scale 2) (s 2) *
      t.halfTerm ((Lattice.monomial U w).scale 2) (s 3))) := by
  unfold joined
  simp only [Values.add _ (diag_ok ..) (diag_ok ..), Values.add _ (half_ok ..) (half_ok ..),
    Values.add _ (integral_add (diag_ok ..) (diag_ok ..)) (diag_ok ..),
    Values.add _ (integral_add (half_ok ..) (half_ok ..)) (integral_add (half_ok ..) (half_ok ..)),
    Values.add _ (integral_add (integral_add (diag_ok ..) (diag_ok ..)) (diag_ok ..))
      (integral_add (integral_add (half_ok ..) (half_ok ..)) (integral_add (half_ok ..) (half_ok ..))),
    diag_term,half_term]

theorem joined_sum (g v w : I → ℤ) (r : R) :
    r^2*t.c^4 * (∑ s ∈ (Rect.wild t.H).points, (datum t U X).term (joined g v w s)) =
    (Lattice.diagonal X v^2 * Lattice.diagonal X g^2 * r *
      (t.half ((Lattice.monomial U v).scale 2) * t.half ((Lattice.monomial U g).scale 2))) *
    (Lattice.diagonal X w ^ 4 * (r*t.half ((Lattice.monomial U w).scale 2)^2)) := by
  rw [Rect.sum_wild]
  simp only [joined_term,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Tate.Trunc.half_series,sym_eq,←Finset.mul_sum,←Finset.sum_mul]
  ring

end ECDLP.Laurent
