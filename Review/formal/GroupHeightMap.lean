import Review.formal.GroupHeight
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

/-!
The symmetric square and the elliptic add-sub map preserve primitivity.
Heights add for the former and double for the latter.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] {K : Type*} [Field K] {ι : Type*}

def sym (u v : Fin 2 → R) : Fin 3 → R :=
  ![u 0*v 0, u 0*v 1+u 1*v 0, u 1*v 1]

def kum (W : WeierstrassCurve R) (z : Fin 3 → R) : Fin 3 → R :=
  ![z 0*z 0 - W.b₄*(z 0*z 2) - W.b₆*(z 1*z 2) - W.b₈*(z 2*z 2),
    2*(z 1*z 0) + W.b₂*(z 0*z 2) + W.b₄*(z 1*z 2) + W.b₆*(z 2*z 2),
    z 1*z 1 - 4*(z 0*z 2)]

lemma sym_ne_zero {u v : Fin 2 → K} (h : u ≠ 0) (k : v ≠ 0) : sym u v ≠ 0 := by
  intro eq
  have left : u 0 * v 0 = 0 := congrFun eq 0
  have mid : u 0 * v 1 + u 1 * v 0 = 0 := congrFun eq 1
  have right : u 1 * v 1 = 0 := congrFun eq 2
  have nu : u 0 = 0 → u 1 ≠ 0 := by
    intro a b
    apply h
    ext i
    fin_cases i
    · exact a
    · exact b
  have nv : v 0 = 0 → v 1 ≠ 0 := by
    intro a b
    apply k
    ext i
    fin_cases i
    · exact a
    · exact b
  rcases mul_eq_zero.mp left with a|a
  · have b := (mul_eq_zero.mp right).resolve_left (nu a)
    rw [a, zero_mul, zero_add] at mid
    exact nv ((mul_eq_zero.mp mid).resolve_left (nu a)) b
  · have b := (mul_eq_zero.mp right).resolve_right (nv a)
    rw [a, mul_zero, add_zero] at mid
    exact nu ((mul_eq_zero.mp mid).resolve_right (nv a)) b

lemma sym_scale (a b : R) (u v : Fin 2 → R) :
    sym (a • u) (b • v) = (a*b) • sym u v := by
  ext i
  fin_cases i <;> simp [sym] <;> ring

lemma kum_scale (W : WeierstrassCurve R) (a : R) (z : Fin 3 → R) :
    kum W (a • z) = (a^2) • kum W z := by
  ext i
  fin_cases i <;> simp [kum] <;> ring

lemma kum_eq (W : WeierstrassCurve R) (z : Fin 3 → R) :
    kum W z = (W.addSubMap · |>.eval z) := by
  ext i
  fin_cases i <;> simp [kum, WeierstrassCurve.addSubMap] <;> ring

lemma kum_ne_zero (W : WeierstrassCurve K) [W.IsElliptic] {z : Fin 3 → K}
    (nz : z ≠ 0) : kum W z ≠ 0 := by rw [kum_eq]; exact W.addSubMap_ne_zero nz

lemma add_sub [DecidableEq K] {W : Affine K} (P Q : W.Point) :
    ∃ t : K, t ≠ 0 ∧ kum W (sym P.xRep Q.xRep) =
      t • sym (P+Q).xRep (P-Q).xRep := by
  obtain ⟨t, nz, eq⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  rw [kum_eq]
  exact ⟨t, nz, eq.symm⟩

def atX (U : ι → K[X]) (x : K) := fun i => (U i).eval x
def lead (U : ι → K[X]) (d : ℕ) := fun i => (U i).coeff d

lemma sym_eval (U V : Fin 2 → K[X]) (x : K) :
    atX (sym U V) x = sym (atX U x) (atX V x) := by
  ext i
  fin_cases i <;> simp [atX, sym]

lemma kum_eval (W : WeierstrassCurve K) (U : Fin 3 → K[X]) (x : K) :
    atX (kum (W.map C) U) x = kum W (atX U x) := by
  ext i
  fin_cases i <;> simp [atX, kum]

lemma Height.symmetric {U V : Fin 2 → K[X]} {d e : ℕ} (h : Height U d) (k : Height V e) :
    Height (sym U V) (d+e) := by
  apply of_top (a := sym (lead U d) (lead V e)) _ (sym_ne_zero h.leading k.leading)
  · intro x
    change atX (sym U V) x ≠ 0
    rw [sym_eval]
    exact sym_ne_zero (h.finite x) (k.finite x)
  · intro i
    fin_cases i
    · exact (h.top 0).mul (k.top 0)
    · exact ((h.top 0).mul (k.top 1)).add ((h.top 1).mul (k.top 0))
    · exact (h.top 1).mul (k.top 1)

lemma Height.kummer {U : Fin 3 → K[X]} {d : ℕ} (h : Height U d)
    (W : WeierstrassCurve K) [W.IsElliptic] : Height (kum (W.map C) U) (d+d) := by
  apply of_top (a := kum W (lead U d)) _ (kum_ne_zero W h.leading)
  · intro x
    change atX (kum (W.map C) U) x ≠ 0
    rw [kum_eval]
    exact kum_ne_zero W (h.finite x)
  · intro i
    have t (i j : Fin 3) := (h.top i).mul (h.top j)
    fin_cases i
    · simpa [kum, lead, map_ofNat] using (((t 0 0).sub ((t 0 2).cmul W.b₄)).sub
        ((t 1 2).cmul W.b₆)).sub ((t 2 2).cmul W.b₈)
    · simpa [kum, lead, map_ofNat] using ((((t 1 0).cmul 2).add ((t 0 2).cmul W.b₂)).add
        ((t 1 2).cmul W.b₄)).add ((t 2 2).cmul W.b₆)
    · simpa [kum, lead, map_ofNat] using (t 1 1).sub ((t 0 2).cmul 4)

end ECDLP.GroupReduction.Trace
