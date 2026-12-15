import Review.formal.GroupRAMLookup
import Review.formal.GroupLattice

/-! Axis arithmetic for the public order and logarithm grids. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth Tate Tate.RankTwo Tate.Schedule.Exec GroupReduction WeierstrassCurve

variable {ι : Type} {e : Env ι} {F : ι → Extension} {W : ∀ i, Affine (F i).K}
    {P Q : ∀ i, (W i).Point} {d D : ι → ℕ}

namespace PublicGrid

abbrev orderAxis (d : ℕ) := Axes.fin (2*d)
abbrev logAxis (d : ℕ) := (orderAxis d).combine (orderAxis d)
def rank {d : ℕ} (a : RadixBox.Axes d) := ((logAxis d).enum.symm a).val

theorem left {d : ℕ} (a : RadixBox.Axis d) : rank (d:=d) (.inl a) = a.val := rfl
theorem right {d : ℕ} (a : RadixBox.Axis d) :
    rank (d:=d) (.inr a) = 2*d+a.val := rfl

theorem order_coordinates {d : ℕ} (D : ℕ) (a : RadixBox.Axis d) :
    (↑(D^a.val):ℤ) = RadixBox.orderMap d D (Lattice.basis a) 0 ∧
    0 = RadixBox.orderMap d D (Lattice.basis a) 1 := by
  simp [RadixBox.orderMap,RadixBox.value,Lattice.basis_apply,ite_mul]

theorem log_coordinates {d : ℕ} (D : ℕ) (a : RadixBox.Axes d) :
    (if rank a<2*d then (↑(D^rank a):ℤ) else 0) =
      RadixBox.logMap d D (Lattice.basis a) 0 ∧
    (if rank a<2*d then 0 else (↑(D^(rank a-2*d)):ℤ)) =
      RadixBox.logMap d D (Lattice.basis a) 1 := by
  cases a with
  | inl a =>
    simp [left,a.isLt,RadixBox.logMap,RadixBox.value,Lattice.basis_apply,ite_mul]
  | inr a =>
    simp [right,RadixBox.logMap,RadixBox.value,Lattice.basis_apply,ite_mul]

theorem orderBasis (p : Poly e.s d) (base : NatE e D)
    (a : ∀ i, RadixBox.Axis (d i)) (h : NatE e (fun i => (a i).val)) :
    Vector2E e (fun i => RadixBox.orderMap (d i) (D i) (Lattice.basis (a i))) := by
  have bound : Poly e.s (fun i => (a i).val) :=
    ((Bound.lit _ 2).mul p).down fun i => (a i).isLt.le
  exact ⟨(IntE.natCast (base.pow h bound)).congr fun i => (order_coordinates _ _).1,
    (IntE.lit _ 0).congr fun i => (order_coordinates _ _).2⟩

theorem logBasis (hd : NatE e d) (p : Poly e.s d) (base : NatE e D)
    (a : ∀ i, RadixBox.Axes (d i)) (h : NatE e (fun i => rank (a i))) :
    Vector2E e (fun i => RadixBox.logMap (d i) (D i) (Lattice.basis (a i))) := by
  have m := (NatE.lit _ 2).mul hd
  have z := (Bound.lit _ 2).mul p
  have bound : Poly e.s (fun i => rank (a i)) :=
    (z.add z).down fun i => ((logAxis (d i)).enum.symm (a i)).isLt.le
  have u := IntE.natCast (base.pow h bound)
  have v := IntE.natCast (base.pow (h.sub m) (bound.down fun _ => Nat.sub_le ..))
  let low := fun i => rank (a i)<2*d i
  exact ⟨(IntE.ite low (h.lt m) u (IntE.lit _ 0)).congr fun i => (log_coordinates _ _).1,
    (IntE.ite low (h.lt m) (IntE.lit _ 0) v).congr fun i => (log_coordinates _ _).2⟩

end PublicGrid

namespace BankE
variable (B : BankE e F)
include B

theorem publicOrder (w : CurveE e (F:=F) W)
    (a : PointE e (F:=F) (W:=W) P) (b : PointE e (F:=F) (W:=W) Q)
    (p : Poly e.s d) (base : NatE e D) :
    PublicE e (F:=F) (I:=fun i => RadixBox.Axis (d i))
      (fun i => Axes.fin (2*d i))
      (fun i => Curve.publicData (P i) (Q i) (RadixBox.orderMap (d i) (D i))) := by
  apply B.publicData w a b (A:=fun i => RadixBox.orderMap (d i) (D i))
  intro κ f r g t ht
  exact PublicGrid.orderBasis (g.poly p) (base.lift g) t ht

theorem publicLog (w : CurveE e (F:=F) W)
    (a : PointE e (F:=F) (W:=W) P) (b : PointE e (F:=F) (W:=W) Q)
    (hd : NatE e d) (p : Poly e.s d) (base : NatE e D) :
    PublicE e (F:=F) (I:=fun i => RadixBox.Axes (d i))
      (fun i => (Axes.fin (2*d i)).combine (Axes.fin (2*d i)))
      (fun i => Curve.publicData (P i) (Q i) (RadixBox.logMap (d i) (D i))) := by
  apply B.publicData w a b (A:=fun i => RadixBox.logMap (d i) (D i))
  intro κ f r g t ht
  exact PublicGrid.logBasis (hd.lift g) (g.poly p) (base.lift g) t ht

end BankE
end ECDLP.RAM

