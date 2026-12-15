import Review.formal.RAMProduct
import Review.formal.RationalMoves
import Review.formal.RootProduct
import Review.formal.NumericalJoint

/-!
# Rational pairs and exact control of the complex square-root sign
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
open ECDLP.Gauss ECDLP.Numerics ECDLP.Numerics.Cost
open DLog.Exponentials DLog.Constants
variable {a b : ι → Pair} {w : ι → Radical} {m d : ι → ℕ}

def pairData (z : Pair) := Data.pair (encQ z.1) (encQ z.2)
def radicalData (z : Radical) := Data.pair (.n z.1.toNat) (pairData z.2)
abbrev PairE (e : Env ι) (z : ι → Pair) := Build e (fun i => pairData (z i))
abbrev RadicalE (e : Env ι) (z : ι → Radical) := Build e (fun i => radicalData (z i))

theorem poly_joint {s : Scale ι} {k : ι → ℕ} (h : Poly s k) (u : ∀ i, Joint (a i) (k i)) :
    Poly s (fun i => (pairData (a i)).size) :=
  ((poly_digit h h (p:=fun i => (a i).1) (fun i => (u i).digits.1)).add
    (poly_digit h h (p:=fun i => (a i).2) (fun i => (u i).digits.2))).add (Bound.lit _ 1)

theorem bool_size (b : Bool) : (Data.n b.toNat).size ≤ 3 :=
  by cases b <;> decide

theorem poly_radical {s : Scale ι} {k : ι → ℕ} (h : Poly s k)
    (u : ∀ i, Joint (w i).2 (k i)) : Poly s (fun i => (radicalData (w i)).size) :=
  (((Bound.lit _ 3).add (poly_joint h (a:=fun i => (w i).2) u)).add
    (Bound.lit _ 1)).down (fun i => Nat.add_le_add_right
      (Nat.add_le_add_right (bool_size (w i).1) _) _)

theorem RatE.digit (h : RatE e p) :
    ∃ k : ι → ℕ, Poly e.s k ∧ ∀ i, Digit (p i) (k i) (k i) :=
  RatE.envelope (Over.refl e) h

namespace PairE

theorem re (h : PairE e a) : RatE e (fun i => (a i).1) := h.fst
theorem im (h : PairE e a) : RatE e (fun i => (a i).2) := h.snd

theorem make (r : RatE e p) (s : RatE e q) : PairE e (fun i => (p i,q i)) := r.pair s
theorem lit (e : Env ι) (z : Pair) : PairE e (fun _ => z) := make (RatE.lit _ _) (RatE.lit _ _)

theorem congr (h : PairE e a) (t : ∀ i, a i=b i) : PairE e b := funext t ▸ h

theorem lift {g : Env κ} {r : κ → ι} (h : PairE e a) (w : Over e g r) :
    PairE g (fun j => a (r j)) := Build.lift (r:=r) h w

theorem joint (h : PairE e a) :
    ∃ k : ι → ℕ, Poly e.s k ∧ ∀ i, Joint (a i) (k i) := by
  obtain ⟨k,b,c⟩ := h.re.digit
  obtain ⟨j,d,f⟩ := h.im.digit
  exact ⟨_,((b.add b).add d).add d,fun i => Joint.of_digits (c i) (f i)⟩

theorem neg (h : PairE e a) : PairE e (fun i => -a i) := make h.re.neg h.im.neg
theorem add (h : PairE e a) (g : PairE e b) : PairE e (fun i => a i+b i) :=
  make (h.re.add g.re) (h.im.add g.im)
theorem sub (h : PairE e a) (g : PairE e b) : PairE e (fun i => a i-b i) :=
  make (h.re.sub g.re) (h.im.sub g.im)
theorem mul (h : PairE e a) (g : PairE e b) :
    PairE e (fun i => DLog.Exponentials.mul (a i) (b i)) :=
  make ((h.re.mul g.re).sub (h.im.mul g.im)) ((h.re.mul g.im).add (h.im.mul g.re))
theorem divNat (h : PairE e a) (k : NatE e n) :
    PairE e (fun i => DLog.Exponentials.divNat (a i) (n i)) :=
  make (h.re.div (RatE.natCast k)) (h.im.div (RatE.natCast k))

theorem recip (h : PairE e a) : PairE e (fun i => QPacket.recip (a i)) :=
  let z := (h.re.mul h.re).add (h.im.mul h.im)
  make (h.re.div z) (h.im.neg.div z)

theorem ite (P : ι → Prop) [DecidablePred P] (z : BoolE e (fun i => decide (P i)))
    (yes : PairE e a) (no : PairE e b) : PairE e (fun i => if P i then a i else b i) :=
  (Build.ite P z yes no).congr fun i => by by_cases h : P i <;> simp [h]

theorem crossed (h : PairE e a) (g : PairE e b) :
    BoolE e (fun i => Numerics.crossed (a i) (b i)) := by
  let z := RatE.lit e 0
  have t := (h.mul g).im
  apply BoolE.congr (((z.le h.im).and ((z.le g.im).and (t.lt z))).or
    ((h.im.lt z).and ((g.im.lt z).and (z.le t))))
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [Numerics.crossed]

theorem sum (h : NatE e n) (t : Poly e.s n) (F : ∀ i, Fin (n i) → Pair)
    (g : PairE (tab h) (fun j => F j.1 j.2)) :
    PairE e (fun i => ∑ j, F i j) := by
  apply (make (RatE.sum h t (fun i j => (F i j).1) g.re)
    (RatE.sum h t (fun i j => (F i j).2) g.im)).congr
  intro i
  exact Prod.ext (map_sum (AddMonoidHom.fst ℚ ℚ) (F i) univ).symm
    (map_sum (AddMonoidHom.snd ℚ ℚ) (F i) univ).symm

end PairE

theorem BoolE.test {l : ι → Bool} (h : BoolE e l) :
    BoolE e (fun i => decide (l i=true)) := h.congr fun _ => by simp

namespace RadicalE

theorem flag (h : RadicalE e w) : BoolE e (fun i => (w i).1) := h.fst
theorem arg (h : RadicalE e w) : PairE e (fun i => (w i).2) := h.snd

theorem attach (h : RadicalE e w) (k : PairE e a) :
    RadicalE e (fun i => Numerics.attach (w i) (a i)) := by
  have c := h.arg.crossed k
  have z : BoolE e (fun i => if Numerics.crossed (w i).2 (a i) then !(w i).1 else (w i).1) :=
    (Build.ite _ c.test h.flag.not h.flag).congr fun i => by
      by_cases v : Numerics.crossed (w i).2 (a i) = true <;> simp [v]
  exact z.pair (h.arg.mul k)

end RadicalE

end ECDLP.RAM

