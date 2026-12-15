import Review.formal.FourierBox
import Review.formal.LaurentPolynomial
import Review.formal.PolarWord
import Review.formal.AuxGenerator

/-!
# From a real-part oracle to the unscaled scalar jet queries

The phase is obtained by finite differences of an unclipped signed
function. No operation ranges over the points of the input box.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open ECDLP.Polar Finset Polynomial

variable {I J : Type} [Fintype I] {d H q : ℕ} [Fact q.Prime]

def labels (I : Type) [Fintype I] (H q : ℕ) :=
  Deform.bound (univ : Finset (Key I)).card (cap H) (q-1)

def period (I : Type) [Fintype I] (H q : ℕ) := 2*labels I H q+1

def index (H : ℕ) (e : Vec J → Word I) (l : ℕ) (a : Key I → ℕ) (y : Vec J) : ℤ :=
  (l:ℤ)*order (e y) + ∑ i, (a i:ℤ) * ((cap H:ℤ)+e y i)

theorem quadratic (e : Vec J → Word I) (deg : Degree e)
    (H l : ℕ) (a : Key I → ℕ) : Quad (index H e l a) :=
  ((deg (.inl false)).left l).add (Quad.sum (fun i _ =>
    (((Aff.const _).quad).add (deg i)).left _))

theorem index_eq (e : Vec J → Word I) (l : ℕ) (a : Key I → ℕ) (y : Vec J)
    (ok : integral (e y)) (fit : ∀ i, |e y i| < (cap H:ℤ)) :
    index H e l a y =
    (Deform.label univ (fun v => (order (e v)).toNat) (fun i v => e v i)
      (cap H) l a y : ℤ) := by
  simp only [index,Deform.label,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg ok,
    Nat.cast_sum,(Deform.shifted _ (fit _)).2.2]

namespace Inputs
noncomputable section
variable (V : Inputs I (ZMod q) H) (o : FourierBox.Oracle)
    (adr : J ≃ Fin d) (lo B : Vec J) (e : Vec J → Word I)

def freq (s : ZMod q) :=
  index H e (Aux.log (Aux.base q) s)
    (fun i => Aux.log (Aux.base q) ((V.pos i).eval s))

def stream (s : ZMod q) : ℕ → ℕ → ℤ :=
  FourierBox.sample adr o lo B (period I H q) (V.freq e s)

def read (s : ZMod q) :=
  Deform.read univ V.pos (cap H) (q-1) (Aux.base q) 16 (V.stream o adr lo B e) s

def atPoint (a : Gates) (b : Choice a) (s : ZMod q) :=
  factor ((Jet.rep V.c).eval s) ((Jet.rep V.r).eval s) a b *
    ((∏ i, ((V.neg i).eval s)^(cap H)) * V.read o adr lo B e s)

def extract (a : Gates) (b : Choice a) (j : ℕ) :=
  Interpolation.recover j (V.atPoint o adr lo B e a b)

variable [Fintype J] [DecidableEq J] (ok : FourierBox.Accurate o)
    (pos : ∀ i, 0 < B i) (deg : Degree e)
    (integ : ∀ y ∈ Poisson.box lo B, integral (e y))
    (fit : ∀ y ∈ Poisson.box lo B, ∀ i, |e y i| < (cap H:ℤ))
include ok pos deg integ fit

theorem read_eq {s : ZMod q} (hs : s ≠ 0) :
    V.read o adr lo B e s = (V.shifted (Poisson.box lo B) e).eval s := by
  have lim (y) (hy : y ∈ Poisson.box lo B) : (order (e y)).toNat ≤ cap H := by
    have := (abs_lt.mp (fit _ hy (.inl false))).2
    unfold order
    omega
  refine Deform.read_eq _ _ _ _ _ _ _ _ (fun i _ y hy => fit y hy i) lim Aux.correct
    (by decide) hs ?_
  intro _ j _ a _
  have u := FourierBox.sample_spec adr o lo B (period I H q) (V.freq e s) ok pos
    (Nat.succ_pos _) j a (quadratic e deg _ _ _)
    (Deform.indexed univ V.pos (fun y => (order (e y)).toNat) (fun i y => e y i)
      (cap H) (Aux.log (Aux.base q)) s)
    (fun y hy => index_eq e _ _ y (integ y hy) (fit y hy))
  norm_num only [Nat.cast_ofNat,show (16:ℝ)/4=4 by norm_num]
  exact u

theorem atPoint_eq (a : Gates) (b : Choice a) {s : ZMod q} (hs : s≠0) :
    V.atPoint o adr lo B e a b s =
      (V.sample (Poisson.box lo B) e a b).eval s := by
  rw [atPoint,read_eq _ _ _ _ _ _ ok pos deg integ fit hs]
  simp only [sample,unshift,←coe_evalRingHom,map_mul,map_factor,map_prod,map_pow]

theorem extract_eq (a : Gates) (b : Choice a) (size : a.length ≤ H)
    (room : allowance (Fintype.card I) H < q-1) {j : ℕ} (hj : j ≤ H) :
    V.extract o adr lo B e a b j =
      Jet.coeff (factor V.c V.r a b * ∑ y ∈ Poisson.box lo B, value V (e y)) j := by
  have r := V.sample_spec (Poisson.box lo B) e a b size fit
  have u : allowance (Fintype.card I) H < Fintype.card (ZMod q)-1 := by
    rw [ZMod.card];exact room
  have l : j < Fintype.card (ZMod q)-1 :=
    (show j ≤ allowance (Fintype.card I) H by unfold allowance;omega).trans_lt u
  rw [←r.2,Jet.coeff_mk _ hj,←Interpolation.coeff _ l (r.1.trans_lt u)]
  unfold extract Interpolation.recover
  congr 1
  exact sum_congr rfl fun s _ => by rw [V.atPoint_eq _ _ _ _ _ ok pos deg integ fit _ _ s.ne_zero]

end
end Inputs
end ECDLP.Laurent
