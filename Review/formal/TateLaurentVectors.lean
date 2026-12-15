import Review.formal.TateLaurentLog

/-!
# Scalar and vector subroutines for unclipped integer phases
Every affine coordinate is recomputed from its explicit input row. The
grading propagates through signed arithmetic, including triangular
numbers of negative arguments.
-/
namespace ECDLP.Tate.Schedule.LaurentReader.Probe
set_option autoImplicit false
open Integer Laurent
variable {I : Type} {N H d k : Nat} {x : Int}

abbrev Cost (N d k : Nat) := Register N 0 d k

abbrev Vector (N d k : Nat) (v : Vec I) := ∀ i, Cost N d k (v i)

def zero : Cost N 0 1 0 := Register.lit _ (by unfold size; omega)

def one : Cost N 0 1 1 := Register.one

def two : Cost N 0 1 2 := Register.lit _ (by unfold size; omega)

def four : Cost N 0 1 4 := Register.lit _ (by unfold size; omega)

def coord (a : x.natAbs≤N+4) : Cost N 0 1 x :=
  Register.read x (by unfold size; omega)

def negative (a : Cost N d k x) : Cost N (d+1) (1+k+1) (-x) := by
  rw [←zero_sub]
  exact (zero.sub a).up (by omega) le_rfl

def triangle (a : Cost N d k x) : Cost N (d+3) (k+(k+2)+1+2) (tri x) := by
  have e : x*(x-1)/2=(tri x:Int) := by
    rw [←tri_double,Int.mul_ediv_cancel_left _ (by decide)]
  rw [←e]
  exact ((a.mul (a.sub one)).div two).up (by omega) le_rfl

def linear {y : Vec (Fin d)} (a : Vector N 0 1 y) (len : d≤N)
    {f : LinearIndex (Fin d)} (lim : f.Bounded (N+4)) : Cost N 3 6 (f.eval y) :=
  let e : Transfer.Enumeration (Fin d) := finCongr (Fintype.card_fin _)
  (coord lim.1).add (Register.table e (by rw [Fintype.card_fin]; exact len)
    (f:=fun i => f.coeff i*y i) fun i => (coord (lim.2 i)).mul (a i))

def vector {v : Vec I} (a : Vector N 3 6 v) : Vector N 5 27 v :=
  fun i => (a i).up (by decide) (by decide)

def diagonal {p : Vec I} (a : Vector N 5 27 p) {r : Nat} (b : Cost N 5 20 r) :
    Vector N 7 80 (diag p r) := by
  rintro ((_|_)|i|⟨i,j⟩)
  · exact zero.up (by decide) (by decide)
  · exact zero.up (by decide) (by decide)
  · exact zero.up (by decide) (by decide)
  exact (b.mul ((a i).mul (a j))).up le_rfl (by decide)

def single {p : Vec I} (a : Vector N 5 27 p) (b : Cost N 0 1 x) :
    Vector N 7 80 (half p x) := by
  rintro ((_|_)|i|⟨i,j⟩)
  · exact (triangle b).up (by decide) (by decide)
  · exact b.up (by decide) (by decide)
  · exact ((a i).mul (two.mul ((two.mul b).sub one))).up (by decide) (by decide)
  exact zero.up (by decide) (by decide)

def product {g v w : Vec I} {s : Slots} (p : Vector N 5 27 g) (a : Vector N 5 27 v)
    (b : Vector N 5 27 w) (t : Vector N 0 1 s) : Vector N 10 566 (joined g v w s) :=
  let u : Cost N 5 20 (2:Nat) := two.up (by decide) (by decide)
  let r : Cost N 5 20 (4:Nat) := four.up (by decide) (by decide)
  fun i => (((diagonal p u i).add (diagonal a u i)).add (diagonal b r i)).add
    (((single a (t 0) i).add (single p (t 1) i)).add
      ((single b (t 2) i).add (single b (t 3) i)))

end ECDLP.Tate.Schedule.LaurentReader.Probe
