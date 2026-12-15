import Review.formal.GaussBinary

/-!
# Scalar accounting in a binary column model

A scan books sixteen linear passes per round, including one terminal
round, over an array wide enough for the largest recorded integer, the
round counter, a sign and carry bits. A linear pass covers an addition,
comparison, fixed-distance shift, conditional copy or subtraction. Using
the sum of the frame sizes also pays for retained recursive frames. This
is a specified arithmetic model. It is independent of the implementation
of arbitrary-precision arithmetic in the Lean runtime.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}


def Scan.columns {α : Type} (z : Scan α) :=
  16*(z.rounds+1)*(max z.rounds.log2 z.peak.log2 + 4)

def scanCap (k : ℕ) := 16*(k+2)*(2*k+6)

theorem Scan.price {α : Type} {z : Scan α} (t : z.rounds = k+1)
    (m : Fits z.peak (2*k+2)) : z.columns ≤ scanCap k := by
  rw [columns,scanCap,t]
  have p := Nat.log2_le_self (k+1)
  have q := m.log2
  exact Nat.mul_le_mul_left _ (by omega)

theorem high (h : Fits x k) : x < 2^(k+1) := by
  rw [Fits] at h
  rw [pow_succ]
  have := Nat.two_pow_pos k
  omega

theorem times_bound (h : Fits x k) (g : Fits y k) :
    let z := times (k+1) x y
    z.out = x*y ∧ z.columns ≤ scanCap k := by
  obtain ⟨p,t,m⟩ := times_spec _ x y (high g)
  refine ⟨p,Scan.price t (Fits.down ?_ m)⟩
  exact max_le (max_le (h.up (by omega)) (g.up (by omega))) ((h.mul g).up (by omega))

theorem divide_bound (h : Fits x k) (g : Fits d k) (p : 0 < d) :
    let z := divide (k+1) x d
    z.out = (x/d,x%d) ∧ z.columns ≤ scanCap k := by
  obtain ⟨e,t,m⟩ := divide_spec _ x d (high h) p
  exact ⟨e,Scan.price t ((show Fits (max x d) k from max_le h g).up (by omega) |>.down m)⟩

theorem root_bound (h : Fits x k) :
    let z := root (k+1) x
    z.out = (Nat.sqrt x,Nat.sqrt x*Nat.sqrt x) ∧ z.columns ≤ scanCap k := by
  have p : x < 4^(k+1) := (high h).trans_le (Nat.pow_le_pow_left (by decide) _)
  obtain ⟨e,t,m⟩ := root_spec _ x p
  exact ⟨e,Scan.price t (((Fits.two.mul h).succ.up (by omega)).down m)⟩

structure Charge (α : Type) where
  out : α
  columns : ℕ

def frameCap (k : ℕ) := 8*(k+3)
def gcdCap (k : ℕ) := (2*k+2+1)*(scanCap k+frameCap k)

/-- At a zero remainder the current second argument is the gcd. -/
def gcd (k : ℕ) : ℕ → ℕ → ℕ → Charge ℕ
  | 0,_,b => ⟨b,frameCap k⟩
  | f+1,a,b =>
    if a = 0 then ⟨b,frameCap k⟩ else
      let r := divide (k+1) b a
      let q := gcd k f r.out.2 a
      ⟨q.out,r.columns+frameCap k+q.columns⟩

theorem gcd_spec (h : Fits x k) (g : Fits y k) (f : ℕ) (p : Euclid.steps x y ≤ f) :
    (gcd k f x y).out = Nat.gcd x y ∧
    (gcd k f x y).columns ≤ (f+1)*(scanCap k+frameCap k) := by
  induction f generalizing x y with
  | zero =>
    have e : x = 0 := by
      by_contra z
      rw [Euclid.steps,dite_eq_right z] at p
      omega
    simp [e,gcd]
  | succ f ih =>
    by_cases z : x = 0
    · rw [gcd,ite_eq_left z,z,Nat.gcd_zero_left]
      exact ⟨rfl,(Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
    rw [Euclid.steps,dite_eq_right z] at p
    obtain ⟨e,s⟩ := divide_bound g h (Nat.pos_of_ne_zero z)
    obtain ⟨u,c⟩ := ih (g.down (Nat.mod_le y x)) h (by omega)
    rw [gcd,ite_eq_right z,Nat.gcd_rec x y]
    simp only [e,u,true_and]
    rw [Nat.succ_mul (f+1),Nat.add_comm (_ * _)]
    exact Nat.add_le_add (Nat.add_le_add_right s _) c

theorem gcd_bound (h : Fits x k) (g : Fits y k) :
    (gcd k (2*k+2) x y).out = Nat.gcd x y ∧
    (gcd k (2*k+2) x y).columns ≤ gcdCap k :=
  gcd_spec h g _ (Euclid.steps_le h y)

end ECDLP.Gauss.Quotient.Recursion.Binary
