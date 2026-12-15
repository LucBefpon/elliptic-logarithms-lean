import Review.formal.TateTransferFraction

/-!
# Naturality of the rational seeds
Transport the arithmetic budget before applying the recursive clearing
recipe. This validates a direct traversal, with no symbolic polynomial
stored or constructed for execution.
-/
namespace ECDLP.Clear.Budget.Hom
set_option autoImplicit false
variable {I R : Type} [DecidableEq I] [CommRing R] {B U : Budget R}
    (φ : Hom B U) (M : Model I R)
    {a : ∀ i, B.C 0 (M.env i)} {b : ∀ i, U.C 0 (M.env i)}
    (h : ∀ i, φ.map (a i)=b i)
include h

theorem model_coefs : φ.coefs (M.coefs a)=M.coefs b := by
  simp -index only [Model.coefs,coefs,plus,times,minus,sub,sq,four,two]
  repeat first
    | simp -index only [φ.cast,φ.up,φ.lit,φ.add,φ.neg,φ.mul,h]
    | erw [φ.up]
    | erw [φ.cast]
    | erw [φ.neg]
    | erw [φ.add]
  rfl

theorem model_single (i : I) : φ.point (M.single a i)=M.single b i := by
  rw [Model.single,Model.single,φ.point_cast]
  simp only [point]
  repeat first | erw [φ.up] | erw [φ.mul] | erw [h]

theorem model_gap (i j : I) : φ.map (M.gap_rep a i j)=M.gap_rep b i j := by
  simp -index only [Model.gap_rep,sub,sq]
  erw [φ.cast,φ.mul]
  repeat first | erw [φ.cast] | erw [φ.add] | erw [φ.neg] | erw [h]
  rfl

theorem model_pair (i j : I) (ne : i≠j) (q : B.C 2 (M.inv (M.gap i j))) :
    φ.point (M.pair a i j ne q)=M.pair b i j ne (φ.map q) := by
  rw [Model.pair,Model.pair,φ.point_cast]
  simp -index only [point,plus,times,minus,sub,sq]
  repeat first
    | simp -index only [φ.cast,φ.up,φ.mul,φ.add,φ.neg,h]
    | erw [φ.up]
    | erw [φ.cast]
    | erw [φ.add]
    | erw [φ.mul]
    | erw [h]
  rfl

end ECDLP.Clear.Budget.Hom
