import Review.formal.RAMDyadic
import Review.formal.GaussRAMProduct

/-!
# Gaussian packet data and evaluation at a lattice point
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

def packetData {d : ℕ} (P : QPacket (Fin d)) :=
  Data.pair (matrixData pairData P.H)
    (.pair (vectorData encQ P.a) (.pair (vectorData encQ P.b) (encQ P.c)))

abbrev PacketE (e : Env ι) {d : ι → ℕ} (P : ∀ i, QPacket (Fin (d i))) :=
  Build e (fun i => packetData (P i))

namespace PacketE

theorem mk (H : MatE e pairData (fun i => (P i).H)) (a : QVecE e (fun i => (P i).a))
    (b : QVecE e (fun i => (P i).b)) (c : RatE e (fun i => (P i).c)) :
    PacketE e P := H.pair (a.pair (b.pair c))

theorem congr (h : PacketE e P) {S : ∀ i, QPacket (Fin (d i))} (q : ∀ i, P i=S i) :
    PacketE e S := funext q ▸ h

theorem lift (h : PacketE e P) {g : Env κ} {ρ : κ → ι} (w : Over e g ρ) :
    PacketE g (fun j => P (ρ j)) := Build.lift (r:=ρ) h w

theorem H (h : PacketE e P) : MatE e pairData (fun i => (P i).H) := h.fst
theorem av (h : PacketE e P) : QVecE e (fun i => (P i).a) := h.snd.fst
theorem bv (h : PacketE e P) : QVecE e (fun i => (P i).b) := h.snd.snd.fst
theorem cv (h : PacketE e P) : RatE e (fun i => (P i).c) := h.snd.snd.snd

theorem re (h : PacketE e P) (hd : NatE e d) (p : Poly e.s d) :
    QMatE e (fun i => (P i).H.map Prod.fst) := by
  apply MatE.generate hd hd p p
  intro κ f ρ w j k u v
  exact PairE.re ((h.H.lift w).get j k u v)

theorem im (h : PacketE e P) (hd : NatE e d) (p : Poly e.s d) :
    QMatE e (fun i => (P i).H.map Prod.snd) := by
  apply MatE.generate hd hd p p
  intro κ f ρ w j k u v
  exact PairE.im ((h.H.lift w).get j k u v)

theorem offset (h : PacketE e P) (u : ZVecE e z) (hd : NatE e d) (p : Poly e.s d) :
    QVecE e (fun i => (P i).offset (z i)) := by
  apply VecE.generate hd p
  intro κ f ρ w j v
  exact (RatE.intCast ((u.lift w).get j v)).sub ((h.av.lift w).get j v)

theorem approximate (h : PacketE e P) (u : ZVecE e z) (hd : NatE e d) (p : Poly e.s d)
    (ht : NatE e t) (pt : Poly e.s t) :
    PairE e (fun i => (P i).approximate (z i) (t i)) := by
  have y := h.offset u hd p
  have r : RatE e (fun i => (P i).widthSq (z i)) :=
    QVecE.dot y (QMatE.mulVec (h.re hd p) y hd hd p p) hd p
  have s : RatE e (fun i => (P i).angle (z i)) :=
    ((QVecE.dot h.bv y hd p).add h.cv).sub
      ((QVecE.dot y (QMatE.mulVec (h.im hd p) y hd hd p p) hd p).div (RatE.lit _ 2))
  have a := ht.add (NatE.lit _ 2)
  have b : Poly e.s (fun i => t i+2) := pt.add (Bound.lit _ 2)
  exact (PairE.make (r.gaussian a b) (RatE.lit _ 0)).mul (s.unitRoot a b)

theorem block (h : PacketE e P) (r : RadicalE e w)
    (hd : NatE e d) (pd : SmallDim e.s d) (hn : NatE e n) (pn : Poly e.s n)
    (ht : NatE e t) (pt : Poly e.s t)
    (A : ι → ℕ → ℚ)
    (factor : ∀ l : ι → ℕ, NatE e l → Poly e.s l → RatE e (fun i => A i (l i))) :
    RatE e (fun i => Numerics.block (P i) (w i) (A i) (n i) (t i)) := by
  let radius := fun i => n i+(t i+1)
  have s : NatE e radius := hn.add (ht.add (NatE.lit _ 1))
  have ps : Poly e.s radius := pn.add (pt.add (Bound.lit _ 1))
  have k := Cube.scaleCode hd hn ht
  have pk := Cube.scalePoly pd.poly pn pt
  have a := hn.add k
  have pa : Poly e.s (fun i => n i + Numerics.scale (d i) (n i) (t i)) := pn.add pk
  have b := a.add (NatE.lit _ 4)
  have pb : Poly e.s (fun i => Numerics.localBits (d i) (n i) (t i)) := pa.add (Bound.lit _ 4)
  have u := r.root (a.add (NatE.lit _ 2)) (pa.add (Bound.lit _ 2))
  have v := PairE.make (factor _ b pb) (RatE.lit e 0)
  apply RatE.stream (s:=fun i => edges (P i) (radius i)) (c:=encI) hd pd
    (Cube.sideCode hd s) (Cube.sidePoly pd.poly ps) k pk
    (fun i j => Cube.walk ⌊(P i).a j⌋ (Packet.radius (d i) (radius i)))
    (Cube.enumeration (P:=P) hd s h.av)
    (fun i => realTerm (P i) (approxRoot (w i) (n i+Numerics.scale (d i) (n i) (t i)+2))
      (A i (Numerics.localBits (d i) (n i) (t i)),0) (Numerics.localBits (d i) (n i) (t i)))
  intro κ g ρ l x a _
  have q := (h.lift l).approximate a (hd.lift l) (l.poly pd.poly) (b.lift l) (l.poly pb)
  exact ((u.lift l).mul ((v.lift l).mul q)).re

end PacketE

end ECDLP.RAM

