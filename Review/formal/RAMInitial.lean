import Review.formal.RAMPacket
import Review.formal.RAMWeights
import Review.formal.RAMRoute
import Review.formal.NumericalInput

/-!
# Initializing a Fourier packet from a rational phase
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

theorem QVecE.plus (h : QVecE e L) (a : QVecE e Y) (u : NatE e d) (v : Poly e.s d) :
    QVecE e (fun i => L i + Y i) := by
  apply VecE.generate u v
  intro κ g r w j q
  exact RatE.add ((h.lift w).get j q) ((a.lift w).get j q)

theorem QVecE.minus (h : QVecE e L) (a : QVecE e Y) (u : NatE e d) (v : Poly e.s d) :
    QVecE e (fun i => L i - Y i) := by
  apply VecE.generate u v
  intro κ g r w j q
  exact RatE.sub ((h.lift w).get j q) ((a.lift w).get j q)

theorem QVecE.denProd (h : QVecE e L) (u : NatE e d) (v : Poly e.s d) :
    NatE e (fun i => ∏ j, (L i j).den) := by
  apply NatE.prod u v (fun i j => (L i j).den)
  have l : RatE (tab u) (fun j => L j.1 j.2) :=
    (h.lift (tab_over u)).get (fun j => j.2) (tab_index u)
  exact l.den

theorem QMatE.denProd {M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ}
    (h : QMatE e M) (u : NatE e d) (v : Poly e.s d) :
    NatE e (fun i => ∏ j, ∏ k, (M i j k).den) := by
  apply NatE.prod u v (fun i j => ∏ k, (M i j k).den)
  have w := tab_over u
  exact QVecE.denProd ((h.lift w).rowAt (fun j => j.2) (tab_index u)) (u.lift w) (w.poly v)

theorem PacketE.common (h : PacketE e P) (u : NatE e d) (v : Poly e.s d) :
    NatE e (fun i => (P i).common) := by
  have a := (QMatE.denProd (h.re u v) u v).mul (QMatE.denProd (h.im u v) u v)
  have b := (QVecE.denProd h.av u v).mul (QVecE.denProd h.bv u v)
  apply (a.mul (b.mul h.cv.den)).congr
  intro i
  simp only [QPacket.common,QPacket.Place,QPacket.entry,Fintype.prod_sum_type,
    Fintype.prod_prod_type,Fintype.prod_unique,Sum.elim_inl,Sum.elim_inr,Matrix.map_apply]

theorem PacketE.gain (h : PacketE e P) (u : NatE e d) (v : Poly e.s d) :
    NatE e (fun i => Numerics.gain (P i)) ∧ Poly e.s (fun i => Numerics.gain (P i)) :=
  ⟨u.mul (h.common u v).bitLength,v.mul (h.common u v).width⟩

theorem PhaseE.neg (a : PhaseE e φ) (u : NatE e d) (v : Poly e.s d) :
    QMatE e (fun i => -(φ i).A) := by
  apply MatE.generate u u v v
  intro κ g r w j k t s
  exact RatE.neg ((a.mat.lift w).get j k t s)

theorem PhaseE.initial (a : PhaseE e φ) (u : NatE e d) (v : Poly e.s d)
    (h : QVecE e L) (x : QVecE e Y) :
    PacketE e (fun i => Numerics.initial (φ i) (L i) (Y i)) := by
  have m := QMatE.mulVec a.mat x u u v v
  have b := QVecE.plus a.lin m u v
  have c := (((QVecE.dot x m u v).div (RatE.lit _ 2)).add (QVecE.dot a.lin x u v)).add a.scalar
  let M := fun i => Matrix.of fun j k =>
    (diagonal (fun j => ((L i j)^2)⁻¹) j k,-(φ i).A j k)
  have code : MatE e pairData M := by
    apply MatE.generate u u v v
    intro κ g r w j k y z
    have t : RatE g (fun i => L (r i) (j i)) := (h.lift w).get j y
    have l : RatE g (fun i => diagonal (fun j => (L (r i) j^2)⁻¹) (j i) (k i)) := by
      apply (RatE.ite _ (y.eq z) (t.pow_lit 2).inv (RatE.lit _ 0)).congr
      intro i
      simp [diagonal_apply,Fin.ext_iff]
    exact PairE.make l (RatE.neg ((a.mat.lift w).get j k y z))
  let S := fun i => (⟨M i,Y i,(φ i).b+(φ i).A *ᵥ Y i,
    Y i ⬝ᵥ (φ i).A *ᵥ Y i / 2 + (φ i).b ⬝ᵥ Y i + (φ i).c⟩ : QPacket (Fin (d i)))
  apply (PacketE.mk (P:=S) code x b c).congr
  intro i
  have z (l : Vec (d i)) : initial.tabQ l = l := by
    funext j
    simp [initial.tabQ,QPacket.storeVec]
  simp only [Numerics.initial,QPacket.cache_eq,z,S,M]

theorem QVecE.control (h : QVecE e L) (u : NatE e d) (v : Poly e.s d) :
    NatE e (fun i => Numerics.control (L i)) := by
  apply (NatE.lit _ 2).add
  apply NatE.sum u v.time (fun i j => axisLimit (L i) j)
  have l : RatE (tab u) (fun j => L j.1 j.2) :=
    (h.lift (tab_over u)).get (fun j => j.2) (tab_index u)
  exact (l.pow_lit 2).ceilNat.add (l.pow_lit 2).inv.ceilNat

theorem NatE.frameCap (h : NatE e d) (a : NatE e B) :
    NatE e (fun i => Packet.cap (d i) (B i)) :=
  ((NatE.lit _ 1).add (h.mul a)).mul
    ((a.mul (((h.add (NatE.lit _ 1)).pow_lit 2).mul (NatE.lit _ 2))).add (NatE.lit _ 1))

end ECDLP.RAM

