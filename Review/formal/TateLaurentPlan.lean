import Review.formal.TateLaurentResult
import Review.formal.LaurentRadix

/-!
# Instantiating the full Laurent batch at a public precision plan
All dimensions and coefficient bounds come from the plan and the
public marker. The input points themselves can be arbitrary.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Clear Laurent FourierBox
noncomputable section
variable {I K : Type} [Fintype I] [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
  {n D : Nat} {p : Plan I} {g : TableOracle} {u : Job I p.d}

structure Price where
  time : Nat
  space : Nat
  ht : 1≤time
  hs : 1≤space

def account (p : Plan I) (char : Nat) (z : Price) : Budget :=
  ⟨p.scans,p.d,char,z.time,z.space,z.ht,z.hs⟩

structure Prepared (p : Plan I) (u : Job I p.d) (n D : Nat) where
  enum : Transfer.Enumeration I
  allowance : p.extra p.H=Laurent.allowance (Fintype.card I) p.H
  valid : u.Valid p.H n D
  narrow : ∀ j i, (u.x j i).Bounded (D+3)
  dep : u.tree.depthOK p.d
  leaves : u.tree.leaves≤2*p.d

namespace Prepared
variable (r : Prepared p u n D)

theorem many (e : p.Prime) : 2^(6*p.d)≤e.q := by
  have h : 6*p.d ≤ Model.height I p.k p.l p.d := by rw [Model.height_eq]; omega
  have l : 2^(6*p.d) ≤ p.B := Nat.pow_le_pow_right (by decide) h
  have b : p.B≤p.H := by
    unfold Plan.H
    exact (Nat.le_mul_of_pos_left _ (by unfold Measure.rate; omega)).trans (Nat.le_succ _)
  have v := (p.stage_room e).loops
  rw [ZMod.card] at v
  omega

include r in
theorem fit (e : p.Prime) : Fit I e.F p.H := by
  apply Fit.make (p.stage_room e) (Nat.succ_pos _)
  have h := (p.sample_room e).1
  rw [r.allowance] at h
  rw [ZMod.card]
  exact h

variable [DecidableEq I] (ok : Accurate (asOracle g))
  (L : BasisLift K p.n) (P Q : W.Point) (A : (I → Int) →+ RankTwo.Index)
  (char : Nat) (z : Price)

def batch (e : p.Prime) (x : e.F) (s : I → Bool) :
    Batch (account p char z) g (p.inputBranch L P Q A e x s) u n D where
  oracle := ok
  v := ofStage (branch (p.stage_room e) (Aux.generator e.q) (Nat.succ_pos _)
    (p.order e) p.rank p.lt (p.curve L e x W) _ (p.invertible e))
      (p.data L e x (Curve.publicData P Q A)) s (p.independent e)
      (fun i j => congrArg (p.reduce L e x) (symmetric P Q A i j)) p.rank p.inj
  enum := r.enum
  fit := r.fit e
  lim := e.hi.le
  size := p.adequate.2.2
  valid := r.valid
  narrow := r.narrow
  count := Counts.make r.valid r.dep r.leaves (many e)
  dep := r.dep
  leaves := r.leaves

def feed : BoxFeeds I p.cut p.bits :=
  fun e x s j => ((r.batch ok L P Q A char z e x s).result j).val

theorem feed_eq : r.feed ok L P Q A char z = p.feed (asOracle g) L P Q A u :=
  funext fun e => funext fun x => funext fun s => funext fun j =>
    ((r.batch ok L P Q A char z e x s).result j).ok

end Prepared
end
end ECDLP.Tate.Schedule.LaurentReader
