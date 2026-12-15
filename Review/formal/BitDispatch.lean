import Review.formal.BitSeries

/-!
# Width-independent initialization for all eleven natural operations

All three schedules are fixed by the opcode. The word lengths are read
using only stack iteration. There is no separate integer width input.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM

def registerCode : Op → Prog
  | .add | .sub | .lt | .eq | .gcd => Wiring.plain.prepare 1 2
  | .le => Wiring.flipped.prepare 1 2
  | .mul => Wiring.middle.prepare 2 6
  | .div | .mod => Wiring.last.prepare 2 6
  | .sqrt | .log2 => Wiring.empty.prepare 2 6

def inputCode : Op → Prog
  | .mul => Format.one.second
  | .div | .mod | .log2 => Format.one.first
  | .sqrt => Format.two.first
  | .gcd => euclid
  | _ => simple

def launch (o : Op) := Prog.duplicatePair ▷ₛ .under (.under (registerCode o)) ▷ₛ inputCode o

theorem registers (o : Op) (x y : ℕ) (s : Pile) :
    let k := BitStacks.width x y
    let z := (setup o k x y).file.store
    Fast (registerCode o) (num x::num y::s) (z.tape.toList::flag z.flag::s) (256*(k+1)) := by
  have u (a : Wiring) := a.prepare_eq 1 2 x y s (by decide) (by decide) (by decide)
  have v (a : Wiring) := a.prepare_eq 2 6 x y s (by decide) (by decide) (by decide)
  dsimp only at u
  rw [show 1 * BitStacks.width x y = BitStacks.width x y from one_mul _] at u
  cases o with
  | add | sub | lt | eq | gcd => exact u .plain
  | le => exact u .flipped
  | mul => exact v .middle
  | div | mod => exact v .last
  | sqrt | log2 => exact v .empty

theorem inputs (o : Op) (x y : ℕ) (s : Pile) :
    let k := BitStacks.width x y
    let z := (setup o k x y).input
    Fast (inputCode o) (num x::num y::s) (digits z.toList.reverse::s) (512*(k+1)^2) := by
  have z (k : ℕ) : 128*(k+1) ≤ 512*(k+1)^2 := by nlinarith
  cases o with
  | add | sub | lt | eq | le => exact (simple_eq x y s).weaken (z _)
  | mul => exact (Format.one.second_eq x y s).weaken (z _)
  | div | mod | log2 => exact (Format.one.first_eq x y s).weaken (z _)
  | sqrt => exact (Format.two.first_eq x y s).weaken (z _)
  | gcd => exact euclid_eq x y s

theorem launch_eq (o : Op) (x y : ℕ) (s : Pile) :
    let k := BitStacks.width x y
    let z := setup o k x y
    Fast (launch o) (num x::num y::s)
      (digits z.input.toList.reverse::z.file.store.tape.toList::flag z.file.store.flag::s)
      (1024*(k+1)^2) := by
  refine (Fast.duplicatePair (num x) (num y) s ≫ₛ ((registers o x y s).under _).under _ ≫ₛ
    inputs o x y _).weaken ?_
  unfold BitStacks.width
  nlinarith

theorem dims (o : Op) (k x y : ℕ) :
    (setup o k x y).w ≤ 2*k+6 ∧ (setup o k x y).len ≤ (k+3)*(2*k+2) := by
  cases o <;> simp only [setup,bank] <;> constructor <;> nlinarith

theorem short (o : Op) : Short (body o) := by
  cases o with
  | add | lt | le => exact fun _ => show 1 ≤ 10 by decide
  | eq | sub => exact fun _ => show 3 ≤ 10 by decide
  | mul => exact times_short
  | div | mod => exact safe_short
  | log2 => exact logarithm_short
  | sqrt => exact root_short
  | gcd => exact Euclidean.short

end ECDLP.BitStacks

