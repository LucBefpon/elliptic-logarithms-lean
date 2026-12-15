import Review.formal.LiftSize
import Review.formal.PrimeSupply
import Review.formal.Interpolation

/-!
# Exact reconstruction for a polynomial-basis field

A lift in the single basis variable Z has signed integer coefficients.
Interpolate separately modulo each eligible prime, stream the CRT, and
reduce with the evaluation homomorphism of the input field. The huge
integer lift and its coefficient table are specification objects only.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open Polynomial Finset SignedCRT

structure Entry (cut b : ℕ) where
  q : ℕ
  lo : cut < q
  hi : q < span cut b
  prime : q.Prime

namespace Entry
variable {cut b : ℕ}

instance (e : Entry cut b) : Fact e.q.Prime := ⟨e.prime⟩

abbrev F (e : Entry cut b) := ZMod e.q

abbrev Values (cut b : ℕ) := ∀ e : Entry cut b, e.F → e.F

def residueAt (a : Values cut b) (j q : ℕ) : ℤ :=
  if h : cut < q ∧ q < span cut b ∧ q.Prime then
    letI : Fact q.Prime := ⟨h.2.2⟩
    let e := Entry.mk q h.1 h.2.1 h.2.2
    (Interpolation.recover j (a e)).val
  else 0

def integer (p : ℕ) (a : Values cut b) (j : ℕ) :=
  fromPrimes p cut b (residueAt a j)

def reduction (e : Entry cut b) (t : e.F) : ℤ[X] →+* e.F :=
  eval₂RingHom (Int.castRingHom _) t

theorem integer_eq (p : ℕ) (a : Values cut b) {P : ℤ[X]} (size : Slim b P)
    (room : b+1 ≤ cut) (spec : ∀ e x, a e x = e.reduction x P)
    {j : ℕ} (hj : j ≤ b) : integer p a j = P.coeff j % p := by
  apply fromPrimes_eq _ _ (size.bound _)
  intro q lo hi prime
  let : Fact q.Prime := ⟨prime⟩
  let e : Entry cut b := ⟨q,lo,hi,prime⟩
  have bq : b < Fintype.card e.F-1 := by
    rw [ZMod.card]
    change b < q-1
    omega
  let T : e.F[X] := P.map (Int.castRingHom _)
  have h : a e = fun x => T.eval x := by
    funext x
    rw [spec]
    exact eval₂_eq_eval_map _
  have deg : T.natDegree < Fintype.card e.F - 1 :=
    (natDegree_map_le.trans size.deg).trans_lt bq
  rw [residueAt,dite_eq_left (show cut < q ∧ q < span cut b ∧ q.Prime from ⟨lo,hi,prime⟩)]
  change (↑(Interpolation.recover j (a e)).val : ℤ) ≡ P.coeff j [ZMOD (e.q:ℤ)]
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val,h,
    Interpolation.coeff _ (hj.trans_lt bq) deg]
  exact Polynomial.coeff_map _ _

def evaluate {R : Type} [CommRing R] (p : ℕ) (α : R) (a : Values cut b) : R :=
  ∑ j ∈ range (b+1), (integer p a j:R)*α^j

theorem cast_mod {R : Type} [CommRing R] (p : ℕ) [CharP R p] (a : ℤ) :
    (↑(a%p) : R) = ↑a := by
  have h : a%(p:ℤ) ≡ a [ZMOD (p:ℤ)] := SignedCRT.mod_eq ..
  have e := (CharP.intCast_eq_zero_iff R p _).mpr (Int.modEq_iff_dvd.mp h)
  rw [Int.cast_sub,sub_eq_zero] at e
  exact e.symm

theorem evaluate_eq {R : Type} [CommRing R] (p : ℕ) [CharP R p] (α : R)
    (a : Values cut b) {P : ℤ[X]} (size : Slim b P)
    (room : b+1 ≤ cut) (spec : ∀ e x, a e x = e.reduction x P) :
    evaluate p α a = eval₂RingHom (Int.castRingHom R) α P := by
  have e : (eval₂RingHom (Int.castRingHom R) α) P =
      ∑ j ∈ range (b+1), (P.coeff j : R) * α^j := by
    change Polynomial.eval₂ (Int.castRingHom R) α P = _
    simpa only [eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,Int.coe_castRingHom]
      using congrArg (Polynomial.eval₂ (Int.castRingHom R) α)
        (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le size.deg))
  rw [evaluate,e]
  refine sum_congr rfl fun j hj => ?_
  rw [integer_eq _ a size room spec (Nat.le_of_lt_succ (mem_range.mp hj)),cast_mod]

end Entry
end ECDLP.Clear
