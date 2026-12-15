import Review.formal.NumericalInitialCode

/-!
# Public preparation of each atom
The exponent in the dyadic multiplicity is the (short) level number.
All other scalar data are small constants, an input bound, or the
integer sample supplied by the streamed index.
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
open Matrix Finset
open scoped Matrix
variable {d s₀ : ℕ} {P : QPacket (Fin d)} {X : Fin d → ℤ}

open ECDLP.Poisson
variable {A : Atom} {q r : ℤ} {lo B : Fin d → ℤ} {f : Fin d → Atom}

def multiRun : Atom → Prog ℚ
  | none => pure 1
  | some ⟨j,_⟩ => do
    let x ← power 2 j
    read .mul 2 x

theorem multi_ok (h : A ∈ atoms n) :
    Check (multiRun A) (Poisson.multiplicity A:ℚ) (levels n+1) (atomBits n) := by
  rcases A with _ | ⟨j,s⟩
  · rw [multiRun]; exact Check.pure (by simp [Poisson.multiplicity])
  have p := (atom_mem h).1
  unfold multiRun atomBits
  refine Check.seq ((power_ok Short.two j).up le_rfl (by omega)) (s:=1) ?_ (by omega)
  exact (command .mul (Short.two.up (by omega)) ((power_two j).up (by omega))).output
    (by simp [Instr.eval,Poisson.multiplicity])

def axesItem (n : ℕ) (q r : ℤ) (A : Atom) : Prog (ℚ × ℚ) := do
  let m ← multiRun A
  let p ← read .mul (width n) r
  let x ← read .div p m
  let y ← read .sub q (1/2)
  let b ← read .mul (sample A) r
  let s ← read .div b m
  let c ← read .add y s
  pure (x,c)

theorem item_ok (h : A ∈ atoms n) (l : Fits q.natAbs a) (g : Fits r.natAbs a) :
    Check (axesItem n q r A) (span n r A,center q r A) (levels n+7) (inputBits n a) := by
  have m := Short.integer (atom_span h).1
  have w := Short.nat (Fits.self (width n))
  have t := Short.integer (atom_span h).2
  have e := Short.integer l
  have u := Short.integer g
  have y := Short.unit.divide Short.two
  unfold axesItem inputBits
  refine Check.seq ((multi_ok h).up le_rfl (by omega)) (s:=6) ?_ (by omega)
  refine first (w.up (by omega)) (u.up (by omega)) ?_ (by decide)
  refine first ((w.times u).up (by omega)) (m.up (by omega)) ?_ (by decide)
  refine first (e.up (by omega)) (y.up (by omega)) ?_ (by decide)
  refine first (t.up (by omega)) (u.up (by omega)) ?_ (by decide)
  refine first ((t.times u).up (by omega)) (m.up (by omega)) ?_ (by decide)
  refine first ((e.minus y).up (by omega)) (((t.times u).divide m).up (by omega)) ?_ (by decide)
  exact Check.pure rfl

def axesRun (n : ℕ) (lo B : Fin d → ℤ) (f : Fin d → Atom) :=
  fill d fun i => axesItem n (lo i) (B i) (f i)

def coords (n : ℕ) (lo B : Fin d → ℤ) (f : Fin d → Atom) :=
  fun i => (span n (B i) (f i), center (lo i) (B i) (f i))

theorem axes_ok (h : f ∈ Fintype.piFinset (fun _ => atoms n))
    (l : ∀ i, Fits (lo i).natAbs a) (g : ∀ i, Fits (B i).natAbs a) :
    Check (axesRun n lo B f) (coords n lo B f) (d*(levels n+7)) (inputBits n a) :=
  fill_ok fun i => item_ok (Fintype.mem_piFinset.mp h i) (l i) (g i)

end Scalar
end ECDLP.Numerics.Cost
