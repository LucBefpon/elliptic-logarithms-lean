import Review.formal.TateExpansion
import Review.formal.TateParity

/-!
# Finite Riemann addition by two parity classes
Define T(X)=−X⁻¹Θ(X²) for a multiplicative character X.  The kernel
T(XYS)T(X/Y) is an alternating form of rank at most two.  This implies the
full shifted elliptic-net identity over every ring with q^(H+1)=0.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R]

namespace Char
instance : Mul (Char R) where
  mul a b := ⟨fun i => a i * b i, by rw [a.zero,b.zero,Semiring.one_mul],
    fun i j => by rw [a.add,b.add]; grobner⟩

@[ext] theorem ext {a b : Char R} (h : ∀ i, a i = b i) : a=b := by
  cases a
  cases b
  congr
  exact funext h

theorem mul_val (a b : Char R) (i : Int) : (a*b) i = a i * b i := rfl
theorem rev_val (a : Char R) (i : Int) : a.rev i = a (-i) := rfl

theorem mul_trivial (a : Char R) : a * trivialChar = a := by
  apply ext
  intro i
  exact Semiring.mul_one _

theorem rev_trivial : (trivialChar : Char R).rev = trivialChar := by
  apply ext
  intro _
  rfl

theorem mul_comm (a b : Char R) : a*b=b*a := by
  apply ext
  intro _
  exact CommSemiring.mul_comm _ _

theorem mul_assoc (a b c : Char R) : a*b*c=a*(b*c) := by
  apply ext
  intro _
  exact Semiring.mul_assoc _ _ _

theorem rev_mul (a b : Char R) : (a*b).rev = a.rev * b.rev := by
  apply ext
  intro _
  rfl

theorem rev_rev (a : Char R) : a.rev.rev=a := by
  apply ext
  intro i
  rw [rev_val,rev_val,Int.neg_neg]

theorem mul_rev (a : Char R) : a*a.rev=trivialChar := by
  apply ext
  intro i
  exact a.inv i

theorem square (a : Char R) : a.scale 2 = a*a := by
  apply ext
  intro i
  change a (2*i) = a i * a i
  rw [show 2*i=i+i by omega, a.add]
end Char

theorem box_outer (n : Nat) (f g : Int → R) :
    box n (fun i j => f i * g j) = sym n f * sym n g := by
  simp only [box,sym_mul]
  rw [CommSemiring.mul_comm (sym n f),←sym_mul]
  apply sym_ext
  intro i
  exact CommSemiring.mul_comm _ _

theorem box_opposite (n : Nat) (f : Int → Int → R) :
    box n (fun i j => -(f i j)) = -box n f := by
  have h : (fun i j => -(f i j)) = (fun i j => (-1:R)*f i j) := by
    funext i j
    grobner
  rw [h]
  simp only [box,sym_mul]
  grobner

theorem parity_pos (i j : Int) :
    (eps (i+j+1):R) * eps (i-j+1) = 1 := by
  unfold eps
  split <;> split <;> first | omega | grobner

theorem parity_neg (i j : Int) :
    (eps (i+j+1):R) * eps (i-j+0) = -1 := by
  unfold eps
  split <;> split <;> first | omega | grobner

def oddOrder (i : Int) := tri (-i) + tri (-i)
def evenOrder (i : Int) := tri i + tri (-i)

theorem odd_eq (i : Int) : (oddOrder i:Int) = i*(i+1) := by
  have h := tri_double (-i)
  simp only [oddOrder,Int.natCast_add]
  grobner

theorem even_eq (i : Int) : (evenOrder i:Int) = i*i := by
  have a := tri_double i
  have b := tri_double (-i)
  have c : i*(i-1) + -i*(-i-1) = 2*(i*i) := by grobner
  simp only [evenOrder,Int.natCast_add]
  omega

theorem pos_order (i j : Int) :
    tri (i+j+1) + tri (i-j+1) = oddOrder i + evenOrder j := by
  have a := tri_double (i+j+1)
  have b := tri_double (i-j+1)
  have d := odd_eq i
  have e := even_eq j
  have c : (i+j+1)*(i+j+1-1) + (i-j+1)*(i-j+1-1) = 2*(i*(i+1)+j*j) := by grobner
  omega

theorem neg_order (i j : Int) :
    tri (i+j+1) + tri (i-j+0) = evenOrder i + oddOrder j := by
  have a := tri_double (i+j+1)
  have b := tri_double (i-j+0)
  have d := even_eq i
  have e := odd_eq j
  have c : (i+j+1)*(i+j+1-1) + (i-j+0)*(i-j+0-1) = 2*(i*i+j*(j+1)) := by grobner
  omega

theorem odd_bound (i : Int) : -(oddOrder i:Int)-1 ≤ i ∧ i ≤ oddOrder i := by
  have := tri_lower (-i)
  unfold oddOrder
  omega

theorem even_bound (i : Int) : -(evenOrder i:Int) ≤ i ∧ i ≤ evenOrder i := by
  have := tri_lower i
  have := tri_lower (-i)
  unfold evenOrder
  omega

namespace Trunc
variable (t : Trunc R)

/-- The odd theta normalization on square roots of the original units. -/
def half (x : Char R) := -x (-1) * t.theta (x.scale 2)

theorem half_odd (x : Char R) : t.half x.rev = -t.half x := by
  have h := x.inv 1
  simp only [half,theta,unitPart,Char.square,Char.mul_val,Char.rev_val,Int.neg_neg]
  grobner

theorem half_zero : t.half trivialChar = 0 := by
  simp only [half,theta,Char.square,Char.mul_val,trivialChar]
  grobner

def halfTerm (x : Char R) (a : Int) := eps a * t.q^tri a * x (2*a-1)

theorem half_series (x : Char R) :
    t.half x = -t.c * sym (t.H+1) (t.halfTerm x) := by
  rw [half,t.theta_expansion,laurent,←Semiring.mul_assoc,
    show -x (-1)*t.c = -t.c*x (-1) by grobner,Semiring.mul_assoc,←sym_mul]
  apply congrArg (-t.c * ·)
  apply sym_ext
  intro a
  change x (-1) * (eps a * t.q^tri a * x (2*a)) = eps a * t.q^tri a * x (2*a-1)
  rw [show 2*a-1= -1+2*a by omega,x.add]
  grobner

def kernelTerm (s x y : Char R) (a b : Int) :=
  eps a * eps b * t.q^(tri a + tri b) *
    x (2*a+2*b-2) * y (2*a-2*b) * s (2*a-1)

theorem kernel_eq (s x y : Char R) (a b : Int) :
    t.halfTerm (x*y*s) a * t.halfTerm (x*y.rev) b = t.kernelTerm s x y a b := by
  simp only [halfTerm,kernelTerm,Char.mul_val,Char.rev_val,Semiring.pow_add]
  rw [show 2*a+2*b-2=(2*a-1)+(2*b-1) by omega,x.add,
      show 2*a-2*b=(2*a-1)+ -(2*b-1) by omega,y.add]
  grobner

theorem kernel_support (s x y : Char R) : Supported (t.H+1) (t.kernelTerm s x y) := by
  intro a b h
  by_cases l : t.H < tri a + tri b
  · rw [kernelTerm,t.vanish _ l] at h
    exact False.elim (h (by grobner))
  have := tri_lower a
  have := tri_lower b
  unfold Inside
  omega

def oddTerm (s x : Char R) (i : Int) := t.q^oddOrder i * s (2*i+1) * x (4*i+2)
def evenTerm (s x : Char R) (i : Int) := t.q^evenOrder i * s (2*i) * x (4*i)

theorem kernel_positive (s x y : Char R) (i j : Int) :
    branch 1 (t.kernelTerm s x y) i j = t.oddTerm s x i * t.evenTerm s y j := by
  rw [branch,kernelTerm,oddTerm,evenTerm,parity_pos,pos_order,Semiring.pow_add,
    show 2*(i+j+1)+2*(i-j+1)-2=4*i+2 by omega,
    show 2*(i+j+1)-2*(i-j+1)=4*j by omega,
    show 2*(i+j+1)-1=(2*i+1)+2*j by omega,s.add]
  grobner

theorem kernel_negative (s x y : Char R) (i j : Int) :
    branch 0 (t.kernelTerm s x y) i j = -(t.evenTerm s x i * t.oddTerm s y j) := by
  rw [branch,kernelTerm,oddTerm,evenTerm,parity_neg,neg_order,Semiring.pow_add,
    show 2*(i+j+1)+2*(i-j+0)-2=4*i by omega,
    show 2*(i+j+1)-2*(i-j+0)=4*j+2 by omega,
    show 2*(i+j+1)-1=2*i+(2*j+1) by omega,s.add]
  grobner

theorem positive_support (s x y : Char R) :
    Supported (t.H+1) (branch 1 (t.kernelTerm s x y)) := by
  intro i j h
  by_cases l : t.H < oddOrder i+evenOrder j
  · rw [branch,kernelTerm,pos_order,t.vanish _ l] at h
    exact False.elim (h (by grobner))
  have := odd_bound i
  have := even_bound j
  unfold Inside
  omega

theorem negative_support (s x y : Char R) :
    Supported (t.H+1) (branch 0 (t.kernelTerm s x y)) := by
  intro i j h
  by_cases l : t.H < evenOrder i+oddOrder j
  · rw [branch,kernelTerm,neg_order,t.vanish _ l] at h
    exact False.elim (h (by grobner))
  have := even_bound i
  have := odd_bound j
  unfold Inside
  omega

def oddSeries (s x : Char R) := sym (t.H+1) (t.oddTerm s x)
def evenSeries (s x : Char R) := sym (t.H+1) (t.evenTerm s x)

theorem kernel (s x y : Char R) :
    t.half (x*y*s) * t.half (x*y.rev) =
      t.c^2 * (t.oddSeries s x * t.evenSeries s y - t.evenSeries s x * t.oddSeries s y) := by
  rw [t.half_series,t.half_series,
    show ∀ x y : R, -t.c*x*(-t.c*y)=t.c^2*(x*y) from fun _ _ => by grobner,
    ←box_outer,box_congr _ (t.kernel_eq s x y),
    parity_sum _ _ (t.kernel_support s x y) (t.positive_support s x y) (t.negative_support s x y),
    box_congr _ (t.kernel_positive s x y),box_congr _ (t.kernel_negative s x y),
    box_outer,box_opposite,box_outer]
  unfold oddSeries evenSeries
  grobner

def chord (s x y : Char R) := t.half (x*y*s)*t.half (x*y.rev)

theorem plucker (s x y z w : Char R) :
    t.chord s x y * t.chord s z w +
    t.chord s y z * t.chord s x w +
    t.chord s z x * t.chord s y w = 0 := by
  simp only [chord,t.kernel]
  grobner

/-- The unrestricted four-argument addition identity of an elliptic net. -/
theorem fay (x y z s : Char R) :
    t.half (x*y*s)*t.half (x*y.rev)*t.half (z*s)*t.half z +
    t.half (y*z*s)*t.half (y*z.rev)*t.half (x*s)*t.half x +
    t.half (z*x*s)*t.half (z*x.rev)*t.half (y*s)*t.half y = 0 := by
  have h := t.plucker s x y z trivialChar
  simp only [chord,Char.rev_trivial,Char.mul_trivial] at h
  grobner

end Trunc
end ECDLP.Tate
