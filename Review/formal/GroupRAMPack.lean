import Review.formal.RAMMachine
import Review.formal.GroupPolynomialSolver

/-!
RAM encodings for arbitrary polynomial-basis fields, long Weierstrass
models, and ordinary points. The validity promises live in Prop. All
visible data consist of naturals and pairs.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.Trace WeierstrassCurve

structure Extension where
  p : ℕ
  n : ℕ
  c : Vector (ZMod p) (n+1)
  prime : p.Prime
  valid : @PolynomialField.Valid p n ⟨prime⟩ c

namespace Extension
variable (F : Extension)

instance : Fact (F.p.Prime) := ⟨F.prime⟩
instance : Fact (PolynomialField.Valid F.c) := ⟨F.valid⟩

abbrev K := Block F.c
abbrev degree := F.n+1
abbrev q := F.p^F.degree

instance : Field F.K := PolynomialField.field F.valid
instance : CharP F.K F.p := PolynomialField.characteristic F.c
instance : Finite F.K := PolynomialField.finite F.c

def relation : Data := table (fun i : Fin F.degree => .n F.c[i.val].val)
def description : Data := .pair (.n F.p) (.pair (.n F.degree) F.relation)

variable {F}

def value (x : F.K) : Data := table (fun i : Fin F.degree => .n (x.get i).val)
def curve (W : Affine F.K) : Data :=
  .pair (value W.a₁) (.pair (value W.a₂) (.pair (value W.a₃) (.pair (value W.a₄) (value W.a₆))))

variable {W : Affine F.K}

def tag : W.Point → ℕ
  | .zero => 0
  | .some .. => 1

def x : W.Point → F.K
  | .zero => 0
  | .some u _ _ => u

def y : W.Point → F.K
  | .zero => 0
  | .some _ v _ => v

def point (P : W.Point) : Data := .pair (.n (tag P)) (.pair (value (x P)) (value (y P)))

def problem (P Q : W.Point) : Data :=
  .pair F.description (.pair (curve W) (.pair (point P) (point Q)))

end Extension

variable {ι : Type} (e : Env ι) {F : ι → Extension}

/-- The represented field setup is accessible in the environment. -/
structure BankE (e : Env ι) (F : ι → Extension) : Prop where
  p : NatE e (fun i => (F i).p)
  degree : NatE e (fun i => (F i).degree)
  length : Poly e.s (fun i => (F i).degree)
  relation : Build e (fun i => (F i).relation)

abbrev FieldE (x : ∀ i, (F i).K) := Build e (fun i => Extension.value (x i))
abbrev CurveE (W : ∀ i, Affine (F i).K) := Build e (fun i => Extension.curve (W i))
abbrev PointE {W : ∀ i, Affine (F i).K} (P : ∀ i, (W i).Point) :=
  Build e (fun i => Extension.point (P i))

end ECDLP.RAM

