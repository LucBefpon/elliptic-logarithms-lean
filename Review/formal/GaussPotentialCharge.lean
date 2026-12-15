import Review.formal.GaussDenominatorCharge

/-!
# Uniform pricing for exact LLL potentials

The potential is a product of successive projected pivots to decreasing
integer powers. Denominators of all partial returned values are bounded
by dilating the current projection and using integral potential. The
projection chain uses the global minor bound.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalLLL (coefficients corrections corrections_apply readTable firstViolation
  sweep read_store sizeReduce)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)
variable {G : QMat n} {H : QMat m} {δ : ℚ} {T : ZMat n}


open DLog.RationalLLL (potential)
variable {r : ℕ}

def power (k : ℕ) (q : ℚ) : ℕ → Charge ℚ
  | 0 => ⟨1,0⟩
  | n+1 =>
    let t := power k q n
    let y := product k t.out q
    ⟨value y,t.columns+y.columns⟩

theorem power_spec (h : Digit u a e) (r : n ≤ N) (p : (e+a)*(N+1) ≤ k) :
    (power k u n).out = u^n ∧ (power k u n).columns ≤ n*rationalCap k := by
  have f := (Nat.le_mul_of_pos_right (e+a) (Nat.succ_pos N)).trans p
  induction n with
  | zero => simp [power]
  | succ n ih =>
    obtain ⟨q,t⟩ := ih (Nat.le_of_succ_le r)
    have v := (Nat.mul_le_mul_left (e+a) ((Nat.le_of_succ_le r).trans (Nat.le_succ N))).trans p
    rw [Nat.add_mul] at v
    obtain ⟨g,c⟩ := product_bound ((sized (h.pow n)).up v) ((sized h).up f)
    simp only [power,q,value_eq g,pow_succ,true_and]
    rw [Nat.succ_mul n (rationalCap k)]
    exact Nat.add_le_add t c

theorem potential_size (h : Window G N a e) :
    Sized (potential G) (e*(N*(N+1))+a*(N*N)) := by
  obtain ⟨p,t⟩ := h.potential_values
  refine ⟨?_,p.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))⟩
  rw [Fits,← Int.ofNat_le,Int.natCast_natAbs]
  exact t

def productWidth (N a e : ℕ) :=
  max (schurWidth a e) (max ((e+a)*(N+1)) (e*(N*(N+1))+a*(N*N)))

def potentialWidth (N a e : ℕ) := productWidth N a (blockDenBits N a e)
def potentialStep (N k : ℕ) := N*rationalCap k+N*(N*schurCap k)+rationalCap k
def potentialCap (N k : ℕ) := N*potentialStep N k

def computePotential (k : ℕ) : (n : ℕ) → QMat n → Charge ℚ
  | 0,_ => ⟨1,0⟩
  | n+1,G =>
    let g := power k (G 0 0) (n+1)
    let x := tab (schurEntry k G)
    let y := computePotential k n (read x)
    let z := product k g.out y.out
    ⟨value z,y.columns+(g.columns+columns x+z.columns)⟩

set_option maxHeartbeats 800000 in
theorem potential_chain (h : Window H N a e) (r : Chain H n G) (p : potentialWidth N a e ≤ k) :
    (computePotential k n G).out = potential G ∧
    (computePotential k n G).columns ≤ n*potentialStep N k := by
  induction n with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ n ih =>
    have g := r.window h
    have s := (le_max_right _ _).trans p
    have h₀ := g.range.digit 0 0
    have z := (le_max_left _ _).trans s
    obtain ⟨b,t⟩ := power_spec h₀ g.rank z
    obtain ⟨x,u⟩ := schur_table g.range ((le_max_left _ _).trans p)
    obtain ⟨m,y⟩ := ih r.step
    have v := (Nat.mul_le_mul_left (blockDenBits N a e+a) (g.rank.trans (Nat.le_succ N))).trans z
    rw [Nat.add_mul] at v
    obtain ⟨a₀,c⟩ := product_bound ((sized (h₀.pow (n+1))).up v)
      ((potential_size (r.step.window h)).up ((le_max_right _ _).trans s))
    rw [tabulate_eq,project_is] at m y a₀ c
    rw [computePotential,potential,tabulate_eq,project_is]
    simp only [x,b,m,value_eq a₀,true_and]
    rw [Nat.succ_mul n (potentialStep N k)]
    exact Nat.add_le_add y (Nat.add_le_add
      (Nat.add_le_add (t.trans (Nat.mul_le_mul_right _ g.rank)) u) c)

theorem potential_spec (h : Window G N a e) (p : potentialWidth N a e ≤ k) :
    (computePotential k n G).out = potential G ∧
    (computePotential k n G).columns ≤ potentialCap N k := by
  obtain ⟨t,u⟩ := potential_chain h Chain.start p
  exact ⟨t,u.trans (Nat.mul_le_mul_right _ h.rank)⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
