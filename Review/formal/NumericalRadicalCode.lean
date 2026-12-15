import Review.formal.NumericalExpCode

/-!
# Integer square roots and both nested radicals
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Binary
variable {α β : Type} {y : α} {r : β} {s j h : ℕ}
open Prog
namespace Scalar

def sqrtRun (u : ℚ) (n : ℕ) (up : Bool) : Prog ℚ := do
  let s ← power 2 n
  let k ← read .mul s s
  let q ← read .mul u k
  let y ← read .sqrt q 0
  let x ← read .add y (if up then 1 else 0)
  read .div x s

theorem sqrt_ok (h : Short u a) (n : ℕ) (up : Bool) :
    Check (sqrtRun u n up) (if up then sqrtApprox u n else radical u n)
      (n+5) (a+2*n+1) := by
  have v := power_two n
  have r := sqrt_input h n
  have p := Short.nat (sqrt_index h n)
  have d : Short (if up then 1 else 0) 0 := by
    split
    · exact Short.unit
    · exact .zero _
  unfold sqrtRun
  refine Check.seq ((power_ok Short.two n).up le_rfl (by omega)) (s:=5) ?_ le_rfl
  refine first (v.up (by omega)) (v.up (by omega)) ?_ (by decide)
  refine first (h.up (by omega)) ((v.times v).up (by omega)) ?_ (by decide)
  simp only [Instr.eval,←sq]
  refine first (r.up (by omega)) (Short.zero _) ?_ (by decide)
  refine first (p.up (by omega)) (d.up (by omega)) ?_ (by decide)
  apply Check.output (command .div (p.plus d) (v.up (by omega)))
  cases up <;> simp [Instr.eval,sqrtApprox,radical,sqrtIndex]

def invSqrtRun (u : ℚ) (n : ℕ) : Prog ℚ := do
  let v ← read .div 1 u
  sqrtRun v n true

theorem invSqrt_ok (h : Short u a) (n : ℕ) :
    Check (invSqrtRun u n) (invSqrtApprox u n) (n+6) (2*a+2*n+1) := by
  unfold invSqrtRun invSqrtApprox
  refine first (Short.unit.up (by omega)) (h.up (by omega)) ?_ (by omega)
  simp only [Instr.eval,one_div]
  exact (sqrt_ok h.inverse n true).up (by omega) (by omega)

def nestedRun (u v : ℚ) (n : ℕ) : Prog ℚ := do
  let r ← sqrtRun u (2*n) false
  let s ← read .add r v
  let x ← read .div s 2
  sqrtRun x n false

theorem nested_ok (h : Short u a) (g : Short v b) (n : ℕ) :
    Check (nestedRun u v n) (nested u v n) (3*n+12) (a+b+12*n+4) := by
  unfold nestedRun
  refine Check.seq ((sqrt_ok h (2*n) false).up le_rfl (by omega)) (s:=n+7) ?_ (by omega)
  have r := radical_size h (2*n)
  refine first (r.up (by omega)) (g.up (by omega)) ?_ (by omega)
  refine first ((r.plus g).up (by omega)) (Short.two.up (by omega)) ?_ (by omega)
  exact (sqrt_ok ((r.plus g).divide Short.two) n false).up (by omega) (by omega)

def signRun (u : ℚ) (flip : Bool) : Prog ℚ :=
  if flip then read .sub 0 u else pure u

theorem sign_ok (h : Short u a) (flip : Bool) :
    Check (signRun u flip) (if flip then -u else u) 1 a := by
  cases flip
  · exact Check.pure rfl
  · exact (command .sub (Short.zero _) h).output (by simp [Instr.eval])

def complexRun (z : Pair) (t : ℕ) : Prog Pair := do
  let x ← read .mul z.1 z.1
  let y ← read .mul z.2 z.2
  let q ← read .add x y
  let a ← nestedRun q z.1 (t+2)
  let v ← read .sub 0 z.1
  let b ← nestedRun q v (t+2)
  let s ← read .lt z.2 0
  let c ← signRun b (s == 1)
  pure (a,c)

theorem complex_ok (h : Joint z a) (t : ℕ) :
    Check (complexRun z t) (squareRoot z t) (6*t+42) (rootBits a t) := by
  have p := (h.fst.power 2).plus (h.snd.power 2)
  unfold complexRun rootBits
  refine first (h.fst.up (by omega)) (h.fst.up (by omega)) ?_ (by omega)
  refine first (h.snd.up (by omega)) (h.snd.up (by omega)) ?_ (by omega)
  refine first ((h.fst.times h.fst).up (by omega)) ((h.snd.times h.snd).up (by omega)) ?_ (by omega)
  simp only [Instr.eval,←sq]
  refine Check.seq ((nested_ok p h.fst (t+2)).up le_rfl (by omega)) (s:=3*t+21) ?_ (by omega)
  refine first (Short.zero _) (h.fst.up (by omega)) ?_ (by omega)
  simp only [Instr.eval,zero_sub]
  refine Check.seq ((nested_ok p h.fst.neg (t+2)).up le_rfl (by omega)) (s:=2) ?_ (by omega)
  refine first (h.snd.up (by omega)) (Short.zero _) ?_ (by omega)
  refine Check.seq ((sign_ok (nested_size p h.fst.neg (t+2)) _).up le_rfl (by omega)) (s:=0)
    ?_ (by decide)
  apply Check.pure
  by_cases e : z.2 < 0 <;> simp [squareRoot,Instr.eval,e]

end Scalar
end ECDLP.Numerics.Cost
