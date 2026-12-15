import Review.formal.GroupTranslation
import Review.formal.GroupMillerSolver

/-!
The large-characteristic digit can be computed on a short model even
when the input equation has all five coefficients. No exceptional case
of the translation is left to the digit oracle.
-/
namespace ECDLP.GroupReduction
open WeierstrassCurve WeierstrassCurve.Affine

lemma DigitSpec.pullback {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {p : ℕ} {read : H → H → Option ℕ} (ok : DigitSpec p read) (f : G →+ H)
    (inj : Function.Injective f) :
    DigitSpec p (fun P Q => read (f P) (f Q)) := by
  intro P Q order killed
  have ord := addOrderOf_injective f inj P
  have spec := ok (f P) (f Q) (ord.trans order) (by rw [← map_nsmul, killed, map_zero])
  change LogSpec P Q (read (f P) (f Q))
  cases e : read (f P) (f Q) with
  | none =>
    rw [e] at spec
    exact fun k h => spec k (by rw [← map_nsmul, h])
  | some k =>
    rw [e] at spec
    obtain ⟨lt, eq⟩ := spec
    rw [ord] at lt
    rw [← map_nsmul] at eq
    exact ⟨lt, inj eq⟩

namespace Miller
variable {K : Type*} [Field K] {p : ℕ}

def simplifyModel (W : Affine K) : Translation K :=
  let s := -W.a₁/2
  let r := -(W.a₂-s*W.a₁-s^2)/3
  let t := -(W.a₃+r*W.a₁)/2
  ⟨r,s,t⟩

lemma simplified [CharP K p] (large : 3 < p) (W : Affine K) :
    ((simplifyModel W).target W).IsShortNF := by
  have n (i : ℕ) (pos : 0 < i) (small : i < p) : (i:K) ≠ 0 :=
    fun e => small.not_ge (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff K p i).mp e))
  have two : (2:K) ≠ 0 := by simpa using n 2 (by decide) (by omega)
  have three : (3:K) ≠ 0 := by simpa using n 3 (by decide) large
  constructor <;> simp only [simplifyModel, Translation.target, Translation.change,
    variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
  · rw [mul_div_cancel₀ _ two, add_neg_cancel]
  · rw [mul_div_cancel₀ _ three]
    ring
  · rw [mul_div_cancel₀ _ two, add_neg_cancel]

variable [DecidableEq K]

def affineSlope (W : Affine K) : W.Point → W.Point → K
  | .some x y _, .some u v _ => W.slope x u y v
  | _,_ => 0

def longDigit (W : Affine K) [W.IsElliptic] (decode : K → ℕ) (p : ℕ)
    (P Q : W.Point) : Option ℕ :=
  let c := simplifyModel W
  digit (affineSlope (c.target W)) decode p (c.hom P) (c.hom Q)

variable [Finite K] [CharP K p] [Fact p.Prime]

lemma short_digit (W : Affine K) [ell : W.IsElliptic] [short : W.IsShortNF]
    (large : 3 < p) (decode : K → ℕ) (constants : ∀ k < p, decode (k:K) = k) :
    DigitSpec p (digit (affineSlope W) decode p) := by
  rcases W with ⟨a₁,a₂,a₃,a₄,a₆⟩
  have h1 : a₁ = 0 := short.a₁
  have h2 : a₂ = 0 := short.a₂
  have h3 : a₃ = 0 := short.a₃
  subst a₁ a₂ a₃
  let : (curve a₄ a₆).IsElliptic := ell
  have eq : affineSlope (curve a₄ a₆) = slope := by
    funext P Q
    cases P <;> cases Q <;> rfl
  change DigitSpec p (digit (affineSlope (curve a₄ a₆)) decode p)
  rw [eq]
  exact digit_spec large decode constants

theorem long_digit_spec (W : Affine K) [W.IsElliptic] (large : 3 < p)
    (decode : K → ℕ) (constants : ∀ k < p, decode (k:K) = k) :
    DigitSpec p (longDigit W decode p) := by
  let : ((simplifyModel W).target W).IsShortNF := simplified large W
  exact (short_digit _ large decode constants).pullback (simplifyModel W).hom
    (simplifyModel W).injective

end Miller
end ECDLP.GroupReduction
