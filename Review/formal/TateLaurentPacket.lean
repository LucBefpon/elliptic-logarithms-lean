import Review.formal.TateLaurentPhase

/-!
# Polarization and rational phase entries
All phase coefficients are returned as signed integer numerators over
the same positive period. Equal axes are allowed, including at dimension
one. The origin is still tested in dimension zero.
-/
namespace ECDLP.Tate.Schedule.LaurentReader.Probe
set_option autoImplicit false
open Integer Laurent Polar
variable {J : Type} [DecidableEq J] {N T j a : Nat} {F : Vec J → Int}

def Probes (N : Nat) (F : Vec J → Int) :=
  ∀ y, (∀ i, (y i).natAbs≤2) → Cost N 15 1186 (F y)

theorem smallAxis (i k : J) : 0≤axis i k ∧ axis i k≤1 := by
  by_cases h : k=i
  · subst k; simp [axis]
  simp [axis,h]

variable (r : Probes N F) (hj : j≤N) (ha : a≤N)

def twist (y : Vec J) (hy : ∀ i, (y i).natAbs≤2) :
    Cost N 17 1190 (twisted F j a y) :=
  (Register.nat _ ha).mul ((r y hy).sub (Register.nat _ hj))

def atZero : Cost N 17 1190 (twisted F j a 0) :=
  twist r hj ha _ (by simp)

def atAxis (i : J) : Cost N 17 1190 (twisted F j a (axis i)) :=
  twist r hj ha _ (fun k => by have := smallAxis i k; omega)

def second (i k : J) : Cost N 20 4763 (matrix (twisted F j a) i k) :=
  let m := twist r hj ha (axis i + axis k) fun t => by
    rw [Pi.add_apply]
    have := smallAxis i t
    have := smallAxis k t
    omega
  ((m.sub (atAxis r hj ha i)).sub (atAxis r hj ha k)).add (atZero r hj ha)

def first (i : J) : Cost N 21 7147 (Polar.vector (twisted F j a) i) :=
  (two.mul ((atAxis r hj ha i).sub (atZero r hj ha))).sub (second r hj ha i i)

inductive Part (J : Type) where
  | pair (i k : J)
  | axis (i : J)
  | origin

def Part.rational (p : ECDLP.Quadratic J) : Part J → ℚ
  | .pair i k => p.A i k
  | .axis i => p.b i
  | .origin => p.c

def Part.numerator (F : Vec J → Int) (T j a : Nat) : Part J → Int
  | .pair i k => 2*(matrix (twisted F j a) i k % T)
  | .axis i => Polar.vector (twisted F j a) i % T
  | .origin => (2*twisted F j a 0) % T

theorem Part.value (x : Part J) :
    x.rational (phase F T j a) = (x.numerator F T j a:ℚ)/T := by
  cases x <;> simp [rational,numerator,phase,packet]

theorem Part.bound (x : Part J) (p : 0<T) : (x.numerator F T j a).natAbs < 2*T := by
  have nz : (T:Int)≠0 := by omega
  have lim (z : Int) := And.intro (Int.emod_nonneg z nz)
    (Int.emod_lt_of_pos z (by omega : 0<(T:Int)))
  cases x with
  | pair i k => have := lim (matrix (twisted F j a) i k); rw [numerator]; omega
  | axis i => have := lim (Polar.vector (twisted F j a) i); rw [numerator]; omega
  | origin => have := lim (2*twisted F j a 0); rw [numerator]; omega

def packetEntry (len : T≤N) (x : Part J) :
    Cost N 22 7200 (x.numerator F T j a) := by
  let t := Register.nat (p:=0) T len
  cases x with
  | pair i k =>
    exact (two.mul ((second r hj ha i k).mod t)).up (by decide) (by decide)
  | axis i =>
    exact ((first r hj ha i).mod t).up (by decide) (by decide)
  | origin =>
    exact ((two.mul (atZero r hj ha)).mod t).up (by decide) (by decide)

end ECDLP.Tate.Schedule.LaurentReader.Probe
