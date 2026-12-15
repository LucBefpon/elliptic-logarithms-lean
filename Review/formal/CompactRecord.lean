import Review.formal.GroupWireQuery

/-!
# A sparse family of valid compact requests

Use the polynomial X^e - 2 and the curve y² = x³ + x. Both point slots
are infinity. Irreducibility is supplied separately. Validity is about the
same record and quotient field that the ordinary solver consumes.
-/
namespace CompactFamily
set_option autoImplicit false
open ECDLP.Wire Polynomial WeierstrassCurve

def sparse (p e : ℕ) : Record :=
  let z := List.replicate e 0
  let t := List.replicate (e-1) 0
  ⟨p,e,2::t,z,z,z,1::t,z,none,none⟩

private theorem zeros (p e : ℕ) : polynomial p (List.replicate e 0) = 0 := by
  induction e with
  | zero => rfl
  | succ e ih => simp [List.replicate_succ,polynomial,ih]

theorem modulus (p e : ℕ) :
    (sparse p e).modulus = X^e - C (2 : ZMod p) := by
  simp [Record.modulus,sparse,polynomial,zeros]
  rfl

private theorem smooth (r : Record) (hp : r.p.Prime) (odd : 2 < r.p)
    (ir : Irreducible r.modulus)
    (az : r.a₁ = List.replicate r.degree 0) (bz : r.a₂ = r.a₁)
    (cz : r.a₃ = r.a₁) (d1 : r.a₄ = 1 :: List.replicate (r.degree-1) 0)
    (ez : r.a₆ = r.a₁) : r.curve.Δ ≠ 0 := by
  let _ : Fact r.p.Prime := ⟨hp⟩
  let _ : Fact (Irreducible r.modulus) := ⟨ir⟩
  let _ : CharP r.K r.p := CharP.of_ringHom_of_ne_zero (AdjoinRoot.of r.modulus)
    r.p hp.ne_zero
  have z : r.element r.a₁ = 0 := by simp [Record.element,az,zeros]
  have a : r.curve.a₁ = 0 := z
  have b : r.curve.a₂ = 0 := show r.element r.a₂ = 0 by rw [bz,z]
  have c : r.curve.a₃ = 0 := show r.element r.a₃ = 0 by rw [cz,z]
  have d : r.curve.a₄ = 1 := by
    change r.element r.a₄ = 1
    simp [Record.element,d1,polynomial,zeros]
  have e : r.curve.a₆ = 0 := show r.element r.a₆ = 0 by rw [ez,z]
  have nd : ¬ r.p ∣ 64 := by
    intro bad
    have small := hp.dvd_of_dvd_pow (show r.p ∣ 2^6 from bad)
    exact odd.not_ge (Nat.le_of_dvd (by decide) small)
  have ne : (64 : r.K) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff r.K r.p 64).not.mpr nd
  norm_num [Δ,b₂,b₄,b₆,a,b,c,d,e,ne]

theorem valid {p e : ℕ} (hp : p.Prime) (odd : 2 < p) (pos : 0 < e)
    (hi : Irreducible (X^e - C (2 : ZMod p))) : (sparse p e).Valid := by
  have ir : Irreducible (sparse p e).modulus := by rw [modulus]; exact hi
  have z : Canonical p e (List.replicate e 0) := by
    refine ⟨List.length_replicate,fun x hx => ?_⟩
    rw [(List.mem_replicate.mp hx).2]
    exact hp.pos
  have t (v : ℕ) (hv : v < p) : Canonical p e (v :: List.replicate (e-1) 0) := by
    refine ⟨by rw [List.length_cons,List.length_replicate]; omega,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    rw [(List.mem_replicate.mp hx).2]
    exact hp.pos
  exact ⟨hp,pos,t 2 odd,ir,z,z,z,t 1 hp.one_lt,z,
    smooth _ hp odd ir rfl rfl rfl rfl rfl,trivial,trivial⟩

#print axioms valid
end CompactFamily
