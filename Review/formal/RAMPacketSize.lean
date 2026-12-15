import Review.formal.RAMBasis
import Review.formal.GaussRAMSize
import Review.formal.NumericalWordSize
import Review.formal.RAMLength
import Review.formal.GaussGrowthWord

/-!
# A uniform space bound for register values at every word prefix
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

open ECDLP.Gauss.Quotient.Ambient (Size)

theorem uniformVector (h : QVecE e L) (u : NatE e d) :
    ∃ k, Poly e.s k ∧ ∀ i j, Digit (L i j) (k i) (k i) := by
  have a := tab_over u
  have b : RatE (tab u) (fun j => L j.1 j.2) := (h.lift a).get (fun i => i.2) (tab_index u)
  obtain ⟨k,p,q⟩ := RatE.envelope a b
  exact ⟨k,p,fun i j => q ⟨i,j⟩⟩

theorem PacketE.encoded (h : PacketE e P) (u : NatE e d) (p : Poly e.s d) :
    ∃ k, Poly e.s k ∧ ∀ i, Encoded (P i) (2^k i) := by
  obtain ⟨X,g₁,x⟩ := QMatE.envelope (h.re u p) u u
  obtain ⟨Y,g₂,y⟩ := QMatE.envelope (h.im u p) u u
  obtain ⟨A,g₃,a⟩ := uniformVector h.av u
  obtain ⟨B,g₄,b⟩ := uniformVector h.bv u
  obtain ⟨C,g₅,c⟩ := h.cv.digit
  let q := fun i => X i+Y i+A i+B i+C i
  have g : Poly e.s q := (((g₁.add g₂).add g₃).add g₄).add g₅
  refine ⟨_,g.add g,fun i => ?_⟩
  have r {z : ℚ} {n : ℕ} (f : Digit z n n) (l : n≤q i) : Size z (2^(q i+q i)) :=
    (f.raise l l).sizes
  exact ⟨fun j k => ⟨r (x i j k) (by unfold q;omega),r (y i j k) (by unfold q;omega)⟩,
    fun j => r (a i j) (by unfold q;omega),fun j => r (b i j) (by unfold q;omega),
    r (c i) (by unfold q;omega)⟩

def packetSize (d a : ℕ) :=
  let l := rationalSize a a
  let v := vectorSize d l
  matrixSize d d (l+l+1)+(v+(v+l+1)+1)+1

theorem packetBound {d a : ℕ} {P : QPacket (Fin d)} (h : Encoded P (2^a)) :
    (packetData P).size ≤ packetSize d a := by
  have q (x : ℚ) (hx : Size x (2^a)) : (encQ x).size ≤ rationalSize a a :=
    encQ_digit (Digit.of_size hx)
  have m (i j : Fin d) : (pairData (P.H i j)).size ≤ rationalSize a a+rationalSize a a+1 :=
    Nat.add_le_add_right (Nat.add_le_add (q _ (h.matrix i j).1) (q _ (h.matrix i j).2)) _
  have H := matrix_size (c:=pairData) (M:=P.H) m
  have x := vector_size (c:=encQ) (x:=P.a) (fun i => q _ (h.fst i))
  have y := vector_size (c:=encQ) (x:=P.b) (fun i => q _ (h.snd i))
  exact Nat.add_le_add_right (Nat.add_le_add H (Nat.add_le_add_right
    (Nat.add_le_add x (Nat.add_le_add_right (Nat.add_le_add y (q _ h.phase)) _)) _)) _

theorem polyPacket {s : Scale ι} (u : Poly s d) (v : Poly s n)
    (h : ∀ i, Encoded (P i) (2^n i)) :
    Poly s (fun i => (packetData (P i)).size) := by
  have l := poly_rationalSize v v
  have b := poly_vectorSize u l
  have m := poly_matrixSize u u ((l.add l).add (Bound.lit _ 1))
  exact ((m.add ((b.add ((b.add l).add (Bound.lit _ 1))).add (Bound.lit _ 1))).add
    (Bound.lit _ 1)).down (fun i => packetBound (h i))

theorem moveCode (u : NatE e d) (b : NatE e n) :
    NatE e (fun i => moveCount (d i) (n i)) :=
  (u.add ((NatE.lit e 3).mul (((u.mul u).add (b.mul u)).add (NatE.lit e 1)))).add u

theorem wordPoly {s : Scale ι} (u : Poly s d) (k : Poly s n) (b : Poly s m) :
    Poly s (fun i => Numerics.Cost.wordBits (d i) (n i) (m i)) :=
  u.prefix k (u.shear b) (u.moves b)

theorem radicalPoly {s : Scale ι} (u : Poly s d) (k : Poly s n) (b : Poly s m) :
    Poly s (fun i => radicalBits (d i) (n i) (m i)) :=
  (u.moves b).mul (((Bound.lit _ 4).mul (u.pivot k (u.shear b) (u.moves b))).add (Bound.lit _ 1))

end ECDLP.RAM

