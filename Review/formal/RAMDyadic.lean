import Review.formal.RAMSweep
import Review.formal.RAMAnalytic
import Review.formal.NumericalCube

/-!
# Uniform dyadic accumulation and translated integer cubes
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

variable {α : Type} {c : α → Data} {s : ∀ i, Fin (d i) → Finset α}

theorem RatE.pack (q : RatE e p) (h : NatE e n) (pn : Poly e.s n) :
    IntE e (fun i => Stream.pack (n i) (p i)) :=
  (q.mul ((RatE.lit _ 2).pow h pn)).floor

theorem RatE.stream (hd : NatE e d) (pd : SmallDim e.s d) (hm : NatE e m)
    (pm : Poly e.s m) (h : NatE e k) (pk : Poly e.s k)
    (C : ∀ i j, Sweep (s i j) (m i)) (r : SweepE e c C)
    (f : ∀ i, (Fin (d i) → α) → ℚ)
    (b : ∀ {κ : Type} {g : Env κ} {ρ : κ → ι}, Over e g ρ →
      ∀ x : ∀ a, Fin (d (ρ a)) → α, VecE g c x →
        (∀ a, x a ∈ Fintype.piFinset (s (ρ a))) → RatE g (fun a => f (ρ a) (x a))) :
    RatE e (fun i => Stream.out (s i) (k i) (f i)) :=
  let z := IntE.sweep hd pd hm pm C r (fun i u => Stream.pack (k i) (f i u))
    (fun w a q g => (b w a q g).pack (h.lift w) (w.poly pk))
  (RatE.intCast z).div ((RatE.lit _ 2).pow h pk)

namespace Cube
open Packet

def walk (x : ℤ) (r : ℕ) : Sweep (Icc (x-r) (x+r)) (2*r+1) where
  read i := x-r+i.val
  keep _ := true
  inside i := by have := i.isLt; rw [mem_Icc]; omega
  unique i j _ _ eq := Fin.ext (by omega)
  onto y h := by
    rw [mem_Icc] at h
    exact ⟨⟨(y-(x-r)).toNat,by omega⟩,rfl,by simp only;omega⟩

theorem taxCode (h : NatE e d) : NatE e (fun i => tax (d i)) :=
  h.mul ((NatE.lit _ 4).add ((NatE.lit _ 2).mul h))

theorem radiusCode (h : NatE e d) (u : NatE e n) : NatE e (fun i => radius (d i) (n i)) :=
  ((u.add (taxCode h)).add (NatE.lit _ 1)).mul
    ((NatE.lit _ 2).mul ((h.add (NatE.lit _ 1)).pow_lit 2))

theorem sideCode (h : NatE e d) (u : NatE e n) : NatE e (fun i => sideCount (d i) (n i)) :=
  ((NatE.lit _ 2).mul (radiusCode h u)).add (NatE.lit _ 1)

theorem sidePoly {s : Scale ι} (h : Poly s d) (u : Poly s n) :
    Poly s (fun i => sideCount (d i) (n i)) :=
  let p := h.mul ((Bound.lit _ 4).add ((Bound.lit _ 2).mul h))
  let r := ((u.add p).add (Bound.lit _ 1)).mul
    ((Bound.lit _ 2).mul ((h.add (Bound.lit _ 1)).pow 2))
  ((Bound.lit _ 2).mul r).add (Bound.lit _ 1)

theorem scaleCode (h : NatE e d) (u : NatE e n) (v : NatE e t) :
    NatE e (fun i => Numerics.scale (d i) (n i) (t i)) :=
  let z := v.add (NatE.lit _ 1)
  ((h.mul (sideCode h (u.add z)).bitLength).add z).add (NatE.lit _ 1)

theorem scalePoly {s : Scale ι} (h : Poly s d) (u : Poly s n) (v : Poly s t) :
    Poly s (fun i => Numerics.scale (d i) (n i) (t i)) :=
  let z := v.add (Bound.lit _ 1)
  ((h.mul (poly_bits (sidePoly h (u.add z)))).add z).add (Bound.lit _ 1)

theorem enumeration (h : NatE e d) (u : NatE e n)
    (a : QVecE e (fun i => (P i).a)) :
    SweepE (s:=fun i => edges (P i) (n i)) e encI
      (fun i j => walk ⌊(P i).a j⌋ (radius (d i) (n i))) := by
  intro κ g r w j t v z
  have c : RatE g (fun i => (P (r i)).a (j i)) := (a.lift w).get j v
  exact ⟨(c.floor.sub (IntE.natCast ((radiusCode h u).lift w))).add
    (IntE.natCast z),BoolE.lit _ true⟩

end Cube

end ECDLP.RAM

