import Review.formal.RAMInitial

/-!
# The two rational coordinate changes in the Fourier word
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}
variable {x y : ι → ℤ}
variable {p q : ι → ℚ}
open Finset ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
variable {n : ι → ℕ}
open ECDLP.Gauss ECDLP.Numerics ECDLP.Numerics.Cost DLog.Exponentials DLog.Constants
open Matrix
open scoped Matrix
variable {m d t k l : ι → ℕ}
variable {P : ∀ i, QPacket (Fin (d i))} {z : ∀ i, Fin (d i) → ℤ}
variable {a b : ι → Pair} {w : ι → Radical}
variable {L Y : ∀ i, Fin (d i) → ℚ} {φ : ∀ i, Phi (d i)} {B : ι → ℕ}
open DLog.FastMatrix (tabulate tabulate_eq)
open QPacket
variable {U V : ∀ i, ZMat (d i)} {H : ∀ i, Pmat (d i)}
variable {i₀ : ∀ i, Fin (d i)}

theorem PairE.scaled (x : IntE e y) (p : PairE e a) :
    PairE e (fun i => zscale (y i) (a i)) :=
  PairE.make ((RatE.intCast x).mul p.re) ((RatE.intCast x).mul p.im)

theorem MatE.rightIntegral (M : MatE e pairData H) (a : ZMatE e U)
    (u : NatE e d) (v : Poly e.s d) :
    MatE e pairData (fun i => right (U i) (H i)) := by
  simp only [right,tabulate_eq]
  apply MatE.generate u u v v
  intro κ f r w j k x y
  have h := tab_over (u.lift w)
  have t := w.trans h
  apply PairE.sum (u.lift w) (w.poly v)
    (fun i l => zscale (U (r i) l (k i)) (H (r i) (j i) l))
  have z := tab_index (u.lift w)
  exact PairE.scaled ((a.lift t).get (fun b => b.2) (fun b => k b.1) z (y.lift h))
    ((M.lift t).get (fun b => j b.1) (fun b => b.2) (x.lift h) z)

theorem MatE.leftIntegral (M : MatE e pairData H) (a : ZMatE e U)
    (u : NatE e d) (v : Poly e.s d) :
    MatE e pairData (fun i => left (U i) (H i)) := by
  simp only [left,tabulate_eq]
  apply MatE.generate u u v v
  intro κ f r w j k x y
  have h := tab_over (u.lift w)
  have t := w.trans h
  apply PairE.sum (u.lift w) (w.poly v)
    (fun i l => zscale (U (r i) (j i) l) (H (r i) l (k i)))
  have z := tab_index (u.lift w)
  exact PairE.scaled ((a.lift t).get (fun b => j b.1) (fun b => b.2) (x.lift h) z)
    ((M.lift t).get (fun b => b.2) (fun b => k b.1) z (y.lift h))

theorem PacketE.changeBasis (p : PacketE e P) (a : ZMatE e U)
    (b : ZMatE e (fun i => QPacket.inverse (U i))) (u : NatE e d) (v : Poly e.s d) :
    PacketE e (fun i => (P i).changeBasis (U i)) := by
  simp only [QPacket.changeBasis,QPacket.cache_eq]
  have t := MatE.transpose b u u v v
  have c := MatE.transpose (ZMatE.toQ b u u v v) u u v v
  exact PacketE.mk ((p.H.rightIntegral b u v).leftIntegral t u v)
    (QMatE.mulVec (ZMatE.toQ a u u v v) p.av u u v v) (QMatE.mulVec c p.bv u u v v) p.cv

theorem ZMatE.diag (a : ZMatE e U) (u : NatE e d) (v : Poly e.s d) :
    QVecE e (fun i => QPacket.diag (U i)) := by
  apply VecE.generate u v
  intro κ f r w j x
  exact (RatE.lit f (2:ℚ)⁻¹).mul (RatE.intCast ((a.lift w).get j j x x))

theorem PacketE.slide (p : PacketE e P) (a : ZMatE e U) (u : NatE e d) (v : Poly e.s d) :
    PacketE e (fun i => (P i).slide (U i)) := by
  have z := QMatE.mulVec (ZMatE.toQ a u u v v) p.av u u v v
  have D := ZMatE.diag a u v
  apply PacketE.mk
  · apply MatE.generate u u v v
    intro κ f r w j k x y
    exact PairE.add ((p.H.lift w).get j k x y)
      (PairE.make (RatE.lit f 0) (RatE.intCast ((a.lift w).get j k x y)))
  · exact p.av
  · exact QVecE.plus (QVecE.minus p.bv z u v) D u v
  · exact (p.cv.add (QVecE.dot D p.av u v)).sub ((QVecE.dot p.av z u v).div (RatE.lit _ 2))

theorem QVecE.replace (a : QVecE e L) (u : NatE e d) (v : Poly e.s d)
    (idx : NatE e (fun i => (i₀ i).val)) (b : RatE e p) :
    QVecE e (fun i => Function.update (L i) (i₀ i) (p i)) := by
  apply VecE.generate u v
  intro κ f r w j y
  have g : RatE f (fun i => L (r i) (j i)) := (a.lift w).get j y
  apply RatE.congr (RatE.ite _ (y.eq (idx.lift w)) (b.lift w) g)
  intro i
  simp [Function.update,Fin.ext_iff]

theorem PacketE.turn (p : PacketE e P) (u : NatE e d) (v : Poly e.s d)
    (idx : NatE e (fun i => (i₀ i).val)) :
    PacketE e (fun i => (P i).turn (i₀ i)) := by
  have x : RatE e (fun i => (P i).a (i₀ i)) := p.av.get i₀ idx
  have y : RatE e (fun i => (P i).b (i₀ i)) := p.bv.get i₀ idx
  have z : PairE e (fun i => (P i).H (i₀ i) (i₀ i)) := p.H.get i₀ i₀ idx idx
  have side {κ : Type} {f : Env κ} {r : κ → ι} (w : Over e f r)
      (j : ∀ i, Fin (d (r i))) (h : NatE f (fun i => (j i).val)) :
      PairE f (fun i => Function.update ((P (r i)).H (i₀ (r i))) (i₀ (r i)) (0,1) (j i)) := by
    have base : PairE f (fun i => (P (r i)).H (i₀ (r i)) (j i)) :=
      (p.H.lift w).get (fun i => i₀ (r i)) j (idx.lift w) h
    apply (PairE.ite _ (h.eq (idx.lift w)) (PairE.lit _ (0,1)) base).congr
    intro i
    simp [Function.update,Fin.ext_iff]
  apply PacketE.mk
  · apply MatE.generate u u v v
    intro κ f r w j k a b
    have l : PairE f (fun i => (P (r i)).H (j i) (k i)) := (p.H.lift w).get j k a b
    have r₀ := a.eq (idx.lift w)
    have r₁ := b.eq (idx.lift w)
    have term := (PairE.ite _ (r₀.disj r₁) (PairE.lit _ 0) l).sub
      ((z.recip.lift w).mul ((side w j a).mul (side w k b)))
    apply Build.congr term
    intro i
    simp only [QPacket.turn,Matrix.of_apply,Fin.val_inj]
  · exact QVecE.replace p.av u v idx y
  · exact QVecE.replace p.bv u v idx x.neg
  · exact p.cv.sub (x.mul y)

end ECDLP.RAM
