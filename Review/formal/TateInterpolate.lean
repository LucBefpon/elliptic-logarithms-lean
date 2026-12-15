import Std

/-!
# Interpolation of a symmetric multi-affine expression
Two anchor values determine each section.  The proof is valid with zero
divisors.  Only the explicitly displayed inverse witnesses are used.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
variable {R A : Type} [CommRing R]

/-- Coordinates of the two-dimensional family in which a section lies. -/
structure Frame (A R : Type) [CommRing R] where
  U : A → R
  V : A → R
  a : A
  b : A
  va : R
  ub : R
  zero : U a = 0
  left : V a * va = 1
  right : U b * ub = 1

/-- Coefficients of a symmetric trilinear form, in descending order. -/
structure Cubic (R : Type) where
  lam : R
  mu : R
  nu : R
  rho : R

namespace Frame
variable (B : Frame A R)

def linear (f : A → R) := ∃ c d : R, ∀ x, f x = c*B.U x + d*B.V x

theorem identify {c d : R} (h : ∀ x, c*B.U x + d*B.V x = 0) :
    c=0 ∧ d=0 := by
  have x := h B.a
  have y := h B.b
  have a := B.left
  have b := B.right
  rw [B.zero] at x
  constructor <;> grobner

theorem anchored {f : A → R} (h : B.linear f) (ha : f B.a=0) (hb : f B.b=0) (x : A) :
    f x = 0 := by
  obtain ⟨c,d,e⟩ := h
  rw [e,B.zero] at ha
  rw [e] at hb
  rw [e]
  have a := B.left
  have b := B.right
  grobner

structure Symmetric (F : A → A → A → R) : Prop where
  swap : ∀ p q r, F p q r = F q p r
  rotate : ∀ p q r, F p q r = F q r p
  section' : ∀ p q, B.linear (F p q)

theorem vanish {F : A → A → A → R} (h : B.Symmetric F)
    (h0 : F B.a B.a B.a=0) (h1 : F B.a B.a B.b=0)
    (h2 : F B.a B.b B.b=0) (h3 : F B.b B.b B.b=0) (p q r : A) : F p q r=0 := by
  have aa (x : A) := B.anchored (h.section' B.a B.a) h0 h1 x
  have ab (x : A) := B.anchored (h.section' B.a B.b)
    (by rw [←h.rotate B.a B.a B.b,h1]) h2 x
  have bb (x : A) := B.anchored (h.section' B.b B.b)
    (by rw [←h.rotate B.a B.b B.b,h2]) h3 x
  have ax (x y : A) := B.anchored (h.section' B.a x)
    (by rw [←h.rotate B.a B.a x,aa]) (by rw [←h.rotate B.b B.a x,h.swap,ab]) y
  have bx (x y : A) := B.anchored (h.section' B.b x)
    (by rw [←h.rotate B.a B.b x,ab]) (by rw [←h.rotate B.b B.b x,bb]) y
  exact B.anchored (h.section' p q) (by rw [←h.rotate B.a p q,ax])
    (by rw [←h.rotate B.b p q,bx]) r

def form (K : Cubic R) (p q r : A) : R :=
  K.lam*B.U p*B.U q*B.U r +
  K.mu*(B.U p*B.U q*B.V r+B.U p*B.V q*B.U r+B.V p*B.U q*B.U r) +
  K.nu*(B.U p*B.V q*B.V r+B.V p*B.U q*B.V r+B.V p*B.V q*B.U r) +
  K.rho*B.V p*B.V q*B.V r

def slope (K : Cubic R) (p q : A) :=
  K.lam*B.U p*B.U q + K.mu*(B.U p*B.V q+B.V p*B.U q) + K.nu*B.V p*B.V q

def offset (K : Cubic R) (p q : A) :=
  K.mu*B.U p*B.U q + K.nu*(B.U p*B.V q+B.V p*B.U q) + K.rho*B.V p*B.V q

theorem form_line (K : Cubic R) (p q r : A) :
    B.form K p q r = B.slope K p q*B.U r + B.offset K p q*B.V r := by
  unfold form slope offset
  grobner

theorem form_symmetric (K : Cubic R) : B.Symmetric (B.form K) := by
  constructor
  · intro p q r
    unfold form
    grobner
  · intro p q r
    unfold form
    grobner
  · intro p q
    exact ⟨_,_,B.form_line K p q⟩

theorem subtract {F G : A → A → A → R} (hf : B.Symmetric F) (hg : B.Symmetric G) :
    B.Symmetric (fun p q r => F p q r - G p q r) := by
  constructor
  · intro p q r
    rw [hf.swap p q r,hg.swap p q r]
  · intro p q r
    rw [hf.rotate p q r,hg.rotate p q r]
  · intro p q
    obtain ⟨a,b,h⟩ := hf.section' p q
    obtain ⟨c,d,g⟩ := hg.section' p q
    refine ⟨a-c,b-d,fun r => ?_⟩
    dsimp only
    rw [h,g]
    grobner

/-- Four values and two precomputed inverses give all coefficients. -/
def fit (F : A → A → A → R) : Cubic R :=
  let d := F B.a B.a B.a * B.va^3
  let c := (F B.a B.a B.b - d * B.V B.a^2 * B.V B.b) * B.va^2 * B.ub
  let b := (F B.a B.b B.b - 2*c*B.V B.a*B.U B.b*B.V B.b -
       d*B.V B.a*B.V B.b^2) * B.va * B.ub^2
  let a := (F B.b B.b B.b - 3*b*B.U B.b^2*B.V B.b -
       3*c*B.U B.b*B.V B.b^2 - d*B.V B.b^3) * B.ub^3
  ⟨a,b,c,d⟩

theorem fit_corners (F : A → A → A → R) :
    F B.a B.a B.a = B.form (B.fit F) B.a B.a B.a ∧
    F B.a B.a B.b = B.form (B.fit F) B.a B.a B.b ∧
    F B.a B.b B.b = B.form (B.fit F) B.a B.b B.b ∧
    F B.b B.b B.b = B.form (B.fit F) B.b B.b B.b := by
  let K := B.fit F
  have d : K.rho = F B.a B.a B.a * B.va^3 := rfl
  have c : K.nu = (F B.a B.a B.b - K.rho * B.V B.a^2 * B.V B.b) * B.va^2 * B.ub := rfl
  have b : K.mu = (F B.a B.b B.b - 2*K.nu*B.V B.a*B.U B.b*B.V B.b -
       K.rho*B.V B.a*B.V B.b^2) * B.va * B.ub^2 := rfl
  have a : K.lam = (F B.b B.b B.b - 3*K.mu*B.U B.b^2*B.V B.b -
       3*K.nu*B.U B.b*B.V B.b^2 - K.rho*B.V B.b^3) * B.ub^3 := rfl
  have l := B.left
  have r := B.right
  change F B.a B.a B.a = B.form K B.a B.a B.a ∧
    F B.a B.a B.b = B.form K B.a B.a B.b ∧
    F B.a B.b B.b = B.form K B.a B.b B.b ∧
    F B.b B.b B.b = B.form K B.b B.b B.b
  simp only [form,B.zero]
  refine ⟨?_,?_,?_,?_⟩
  · rw [d]; grobner
  · rw [c]; grobner
  · rw [b]; grobner
  · rw [a]; grobner

theorem interpolate {F : A → A → A → R} (h : B.Symmetric F) (p q r : A) :
    F p q r = B.form (B.fit F) p q r := by
  obtain ⟨a,b,c,d⟩ := B.fit_corners F
  have sub := B.subtract h (B.form_symmetric (B.fit F))
  have z := B.vanish sub (by rw [a]; grobner) (by rw [b]; grobner)
    (by rw [c]; grobner) (by rw [d]; grobner) p q r
  grobner

end Frame
end ECDLP.Tate
