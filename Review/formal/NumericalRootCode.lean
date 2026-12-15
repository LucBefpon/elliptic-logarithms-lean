import Review.formal.NumericalRadicalCode

/-!
# A binary-tracked branch and one terminal radical
Repeated conjugations at the negative real axis use the same strict
and non-strict inequalities as the argument proof.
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

variable {R : Radical}

def rootRun (r : Radical) (t : ℕ) : Prog Pair := do
  let z ← complexRun r.2 t
  let x ← signRun z.1 r.1
  let y ← signRun z.2 r.1
  pure (x,y)

theorem root_ok (e : Joint R.2 a) (t : ℕ) :
    Check (rootRun R t) (approxRoot R t) (6*t+44) (rootBits a t) := by
  unfold rootRun
  have h := squareRoot_size e t
  refine Check.seq (complex_ok e t) (s:=2) ?_ (by omega)
  refine Check.seq (sign_ok h.fst R.1) (s:=1) ?_ (by decide)
  refine Check.seq (sign_ok h.snd R.1) (s:=0) ?_ (by decide)
  apply Check.pure
  cases u : R.1 <;> simp [approxRoot,u]
  rfl

def attachRun (r : Radical) (z : Pair) : Prog Radical := do
  let u ← times r.2 z
  let a ← read .lt r.2.2 0
  let b ← read .lt z.2 0
  let c ← read .lt u.2 0
  let x := a == 1
  let y := b == 1
  let w := c == 1
  pure ((if (!x && !y && w) || (x && y && !w) then !r.1 else r.1),u)

theorem attach_ok (e : Joint R.2 a) (h : Joint z b) :
    Check (attachRun R z) (attach R z) 9 (a+b+1) := by
  unfold attachRun
  refine Check.seq ((times_ok e h).up le_rfl (by omega)) (s:=3) ?_ (by decide)
  refine first (e.snd.up (by omega)) (Short.zero _) ?_ (by decide)
  refine first (h.snd.up (by omega)) (Short.zero _) ?_ (by decide)
  refine first (e.times h).snd (Short.zero _) ?_ (by decide)
  apply Check.pure
  by_cases w₁ : R.2.2 < 0 <;> by_cases w₂ : z.2 < 0 <;>
    by_cases w₃ : (mul R.2 z).2 < 0 <;>
    simp [attach,crossed,Instr.eval,←not_lt,w₁,w₂,w₃]

def accumulate (r : Radical) : List Pair → Prog Radical
  | [] => pure r
  | z::l => do
    let s ← attachRun r z
    accumulate s l

theorem accumulate_ok {l : List Pair} (e : Joint R.2 a) (h : ∀ z ∈ l, Joint z b) :
    Check (accumulate R l) (l.foldl attach R) (9*l.length) (a+l.length*(b+1)) := by
  induction l generalizing a R with
  | nil => rw [accumulate,List.foldl_nil]; exact Check.pure rfl
  | cons z l ih =>
    have q := h z (by simp)
    have p : Joint (attach R z).2 (a+b+1) := e.times q
    rw [accumulate,List.foldl_cons,List.length_cons,Nat.succ_mul l.length (b+1),Nat.mul_succ]
    refine Check.seq ((attach_ok e q).up le_rfl (by omega)) (s:=9*l.length) ?_ (by omega)
    exact (ih p (fun w j => h w (by simp [j]))).up le_rfl (by omega)

theorem fold_ok {l : List Pair} (h : ∀ z ∈ l, Joint z b) :
    Check (accumulate (false,(1,0)) l) (foldRoot l) (9*l.length) (l.length*(b+1)) := by
  exact (accumulate_ok (R:=(false,(1,0))) Joint.unit h).up le_rfl (by omega)

end Scalar
end ECDLP.Numerics.Cost
