import Review.formal.GroupTraceLadder
import Mathlib.Tactic.Linarith

/-!
Upper degrees and top coefficients of the denominator ladder, without
a characteristic restriction. The leading coefficient is the square of
the multiplier. It is nonzero for the chosen auxiliary primes.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open WeierstrassCurve Polynomial
variable {K : Type*} [Field K]

lemma Top.change {P : K[X]} {a b : K} {d e : ℕ}
    (h : Top P d a) (index : d = e) (coeff : a = b) : Top P e b :=
  index ▸ coeff ▸ h

namespace Ladder
structure Shape (u : Fin 2 → K[X]) (d : ℕ) (a : K) : Prop where
  h : Top (u 0) (d+1) 1
  e : Top (u 1) d a

structure Triple (z : Fin 3 → K[X]) (d : ℕ) (a b : K) : Prop where
  s : Top (z 0) (d+2) 1
  t : Top (z 1) (d+1) a
  u : Top (z 2) d b

variable {u v : Fin 2 → K[X]} {z : Fin 3 → K[X]} {d e : ℕ} {a b : K}

lemma Shape.sym (p : Shape u d a) (q : Shape v e b) :
    Triple (Trace.sym u v) (d+e) (a+b) (a*b) := by
  refine ⟨(p.h.mul q.h).change (by omega) (by ring), ?_, p.e.mul q.e⟩
  have first := (p.h.mul q.e).change (e:=d+e+1) (by omega) (show 1*b=b by ring)
  have second := (p.e.mul q.h).change (e:=d+e+1) (by omega) (show a*1=a by ring)
  exact (first.add second).change rfl (add_comm _ _)

lemma Triple.kum (p : Triple z d a b) (W : WeierstrassCurve K) :
    Triple (Trace.kum (W.map C) z) (2*d+2) (2*a) (a*a-4*b) := by
  have s := p.s
  have t := p.t
  have u := p.u
  have su := s.mul u
  have tu := t.mul u
  have uu := u.mul u
  constructor
  · have i := (s.mul s).change (e:=2*d+2+2) (by omega) (show (1:K)*1=1 by ring)
    have j := (su.cmul W.b₄).raise (e:=2*d+2+2) (by omega)
    have k := (tu.cmul W.b₆).raise (e:=2*d+2+2) (by omega)
    have l := (uu.cmul W.b₈).raise (e:=2*d+2+2) (by omega)
    simpa [Trace.kum] using ((i.sub j).sub k).sub l
  · have i := ((t.mul s).cmul 2).change (e:=2*d+2+1) (by omega)
      (show 2*(a*1)=2*a by ring)
    have j := (su.cmul W.b₂).raise (e:=2*d+2+1) (by omega)
    have k := (tu.cmul W.b₄).raise (e:=2*d+2+1) (by omega)
    have l := (uu.cmul W.b₆).raise (e:=2*d+2+1) (by omega)
    simpa [Trace.kum, map_ofNat] using ((i.add j).add k).add l
  · have i := (t.mul t).change (e:=2*d+2) (by omega) rfl
    have j := (su.cmul 4).change (e:=2*d+2) (by omega) (show 4*(1*b)=4*b by ring)
    simpa [Trace.kum, map_ofNat] using i.sub j

lemma Shape.dbl (p : Shape u d a) (W : WeierstrassCurve K) :
    Shape (Ladder.dbl (W.map C) u) (2*(d+d)+3) (4*a) := by
  have t := (p.sym p).kum W
  exact ⟨t.s, t.t.change rfl (by ring)⟩

lemma Triple.next_linear (p : Triple z d a b) (adj : a-b=1) :
    Shape ![z 1 - z 2 * X, z 2] d b :=
  ⟨(p.t.sub (p.u.mul Top.x)).change rfl (by rwa [mul_one]), p.u⟩

lemma Shape.next (p : Shape u d a) (q : Shape v e b) (W : WeierstrassCurve K)
    (adj : 2*(a+b)-(a-b)^2=1) :
    Shape (Ladder.next (W.map C) X u v) (2*(d+e)+2) ((a-b)^2) := by
  have t := (p.sym q).kum W
  rw [show (a+b)*(a+b)-4*(a*b)=(a-b)^2 by ring] at t
  exact t.next_linear adj

lemma Shape.change (p : Shape u d a) (index : d = e) (coeff : a = b) :
    Shape u e b := index ▸ coeff ▸ p

lemma pair_shape (W : WeierstrassCurve K) (n : ℕ) (pos : 0 < n) :
    Shape (pair (W.map C) X n) (n^2-1) ((n:K)^2) := by
  revert n
  apply induction
  · rw [pair_one, Nat.cast_one, one_pow, one_pow]
    exact ⟨Top.x, Top.one⟩
  · intro j hj ih
    rw [pair_even _ _ hj]
    apply (ih.dbl W).change
    · have : 0 < j^2 := pow_pos hj _
      rw [mul_pow]
      omega
    · push_cast
      ring
  · intro j hj ih1 ih2
    rw [pair_odd _ _ hj]
    apply (ih1.next ih2 W (by push_cast; ring)).change
    · have a : 0 < j^2 := pow_pos hj _
      have b : 0 < (j+1)^2 := pow_pos (by omega) _
      have e : (2*j+1)^2+1 = 2*((j+1)^2+j^2) := by ring
      omega
    · push_cast
      ring

lemma denominator_degree (W : WeierstrassCurve K) {n : ℕ} (pos : 0 < n)
    (nz : (n:K) ≠ 0) : (denominator W n).natDegree = n^2-1 :=
  (pair_shape W n pos).e.exact_degree (pow_ne_zero _ nz)

lemma denominator_positive (W : WeierstrassCurve K) {n : ℕ} (large : 1 < n)
    (nz : (n:K) ≠ 0) : 0 < (denominator W n).natDegree := by
  rw [denominator_degree W (by omega) nz]
  have : 1 < n^2 := one_lt_pow₀ large (by decide : (2:ℕ) ≠ 0)
  omega

end Ladder
end ECDLP.GroupReduction.Trace
