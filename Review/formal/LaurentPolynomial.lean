import Review.formal.LaurentUnits
import Review.formal.LiftBranch
import Review.formal.SingleLabel

/-!
# Fused interpolation after restoring the signed powers

Multiply by the polynomial representatives of the INVERSE jets. Pointwise
field inverses of evaluations would be wrong here. Both the constant
factors and all compensating powers can be multiplied before a single
coefficient extraction.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open Finset Polynomial
noncomputable section

variable {I D K R S : Type} [CommRing R] [CommRing S] [Field K] {H : ℕ}

theorem map_scalar (f : R →+* S) (c r : R) (z : Marker.Gate) (b : Fin 4) :
    f (scalar c r z b) = scalar (f c) (f r) z b := by
  cases z <;> simp only [scalar] <;> split <;> simp

theorem map_factor (f : R →+* S) (c r : R) (a : Gates) (b : Choice a) :
    f (factor c r a b) = factor (f c) (f r) a b := by
  simp only [factor,map_prod,map_scalar]

theorem factor_degree (c r : Jet K H) (a : Gates) (b : Choice a) :
    (factor (Jet.rep c) (Jet.rep r) a b).natDegree ≤ a.length*(6*H) := by
  have u : (Jet.rep r^2 * Jet.rep c^4).natDegree ≤ 6*H := by
    rw [show 6*H=2*H+4*H by omega]
    exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (Jet.rep_small r)))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (Jet.rep_small c))))
  unfold factor
  conv_rhs => rw [←show Fintype.card (Row a) = a.length from Fintype.card_fin _]
  refine Clear.degree_prod _ fun i => ?_
  have v := (Jet.rep_small c).trans (by omega : H ≤ 6*H)
  cases a.get i <;> simp only [scalar] <;> split <;> simp [u,v]

def keys (m : ℕ) := 2+(m+m*m)

def allowance (m H : ℕ) :=
  H*(6*H) + (keys m*(cap H * H) + (cap H + keys m*(2*cap H*H))) + H + 1

namespace Inputs
variable [Fintype I] (V : Inputs I K H)

def pos (i : Key I) := Jet.rep (V.units i).val

def neg (i : Key I) := Jet.rep ((V.units i)⁻¹).val

def unshift := ∏ i, (V.neg i)^(cap H)

theorem degree : V.unshift.natDegree ≤ keys (Fintype.card I)*(cap H * H) := by
  rw [show keys (Fintype.card I) = Fintype.card (Key I) from (key_card I).symm]
  exact Clear.degree_prod _ (fun i => natDegree_pow_le.trans
    (Nat.mul_le_mul_left _ (Jet.rep_small _)))

variable (S : Finset D) (e : D → Word I)

def shifted := Deform.liftPoly S univ V.pos
  (fun y => (order (e y)).toNat) (fun k y => e y k) (cap H)

def sample (a : Gates) (b : Choice a) :=
  factor (Jet.rep V.c) (Jet.rep V.r) a b * (V.unshift * V.shifted S e)

theorem sample_spec (a : Gates) (b : Choice a) (size : a.length ≤ H)
    (bound : ∀ y ∈ S, ∀ i, |e y i| < (cap H:ℤ)) :
    (V.sample S e a b).natDegree ≤ allowance (Fintype.card I) H ∧
    (Jet.mk (V.sample S e a b) : Jet K H) = factor V.c V.r a b * ∑ y ∈ S, value V (e y) := by
  have lim : ∀ y ∈ S, (order (e y)).toNat ≤ cap H := by
    intro y hy
    have := (abs_lt.mp (bound _ hy (.inl false))).2
    unfold order
    omega
  constructor
  · have d : (V.shifted S e).natDegree ≤ cap H + keys (Fintype.card I)*(2*cap H*H) := by
      rw [show keys (Fintype.card I) = (univ : Finset (Key I)).card by rw [card_univ,key_card];rfl]
      exact Deform.degree_bound _ _ _ _ _ _ (fun _ _ => Jet.rep_small _) lim
        (fun i _ y hy => bound y hy i)
    refine (natDegree_mul_le.trans (Nat.add_le_add (factor_degree _ _ a b)
      (natDegree_mul_le.trans (Nat.add_le_add V.degree d)))).trans ?_
    unfold allowance
    have := Nat.mul_le_mul_right (6*H) size
    omega
  · rw [sample,map_mul,map_factor,Jet.mk_rep,Jet.mk_rep,map_mul,unshift,map_prod]
    simp only [neg,map_pow,Jet.mk_rep]
    exact congrArg (factor V.c V.r a b * ·)
      (Deform.restore S univ V.pos _ _ (cap H) Jet.mk V.units (fun i _ => Jet.mk_rep _)
        (fun i _ y hy => bound y hy i))

end Inputs
end
end ECDLP.Laurent
