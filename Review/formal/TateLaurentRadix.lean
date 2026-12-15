import Review.formal.TateLaurentComplete

/-!
# The two public box routines
These resource conclusions make no assumption on the points, the order
of a point, subgroup membership or signed noncollision. The prefix
argument is immaterial to a single box.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Clear Clear.Radix Laurent FourierBox Parameters GroupReduction GroupReduction.RadixBox
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
    {b p n D : Nat} {lo B : Digits b} (hb : 0<b) (a : RadixData b p n D)
    (h : ValidBox D lo B)

def prepareOrder : Prepared (single b allowance) (orderJob n D lo B) n D where
  enum := finCongr (Fintype.card_fin _)
  allowance := by rw [Fintype.card_fin]; rfl
  valid := orderValid hb a h
  narrow j i := (order_narrow ((Nat.two_pow_pos _).trans a.lower) (by decide) j i).bounded
  dep := (tree_fits a).2.1
  leaves := (tree_fits a).2.2

def prepareLog : Prepared (pair b allowance) (logJob n D lo B) n D where
  enum := (finCongr (by rw [Fintype.card_sum,Fintype.card_fin])).trans finSumFinEquiv.symm
  allowance := by
    rw [Fintype.card_sum,Fintype.card_fin,show 2*dim b+2*dim b=4*dim b by omega]
    rfl
  valid := logValid hb a h
  narrow j i := (log_narrow ((Nat.two_pow_pos _).trans a.lower) (by decide) j i).bounded
  dep := (tree_fits a).2.1
  leaves := (tree_fits a).2.2

variable {g : TableOracle} (ok : FourierBox.Accurate (asOracle g))
    (L : BasisLift K b) (hp : 0<p) (z : Price)

def order (P : W.Point) (t : Nat) :
    Run (account (single b allowance) p z) 23519 (spare (Axis (dim b)) (dim b))
      ((built (asOracle g) L p W).order n D P t lo B) :=
  (prepareOrder hb a h).transfer ok L (Signed.half n P) (Signed.half n P)
    (orderMap _ D) hp z

def logarithm (P Q : W.Point) (t : Nat) :
    Run (account (pair b allowance) p z) 23519 (spare (Axes (dim b)) (dim b))
      ((built (asOracle g) L p W).logarithm n D P Q t lo B) :=
  (prepareLog hb a h).transfer ok L (Signed.half n P) (Signed.half n Q)
    (logMap _ D) hp z

end
end ECDLP.Tate.Schedule.LaurentReader
