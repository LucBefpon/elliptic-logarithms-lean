import Review.formal.TateLazyTab

/-!
# Four-register microprograms for leaves and joins
The input to a local expression is a reader of field values. A terminal
reads the public seed data. A join reads its seven numerical children.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open ECDLP.Tate.Lattice Clear
variable {K I : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq I]
    {n : Nat} {p : Coordinate PUnit}

abbrev Micro (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : Nat) :=
  Four (Word K 0 d)

def output (a : (Fraction.budget K 0).Pair n p) : Micro K (3*n+1) :=
  ((a.e.1.finish,a.e.2.finish),(a.h.1.finish,a.h.2.finish))

def value (a : Micro K n) : Four K :=
  ((a.1.1.run,a.1.2.run),(a.2.1.run,a.2.2.run))

theorem output_eq (a : (Fraction.budget K 0).Pair n p) :
    value (output a)=collect ((Fraction.interp K 0).point a) := by
  simp only [value,output,Diff.run_finish]
  rfl

def read (E : Key I → K) (i : Key I) : Word K 0 0 := Word.read (E i)

omit [DecidableEq I] in
theorem read_eq (E : Key I → K) : Fraction.values (read E)=E := rfl

def terminalCode (E : Key I → K) {v : I → Int} (u : Ready v n) :
    Micro K (3*(8+9*n)+1) :=
  let m := trivialModel I
  output ((Fraction.ready (read E)).recipe m.family m.valid m.admiss u.val n u.property)

theorem terminal_eq (E : Key I → K) {v : I → Int} (u : Ready v n) :
    value (terminalCode E u)=leaf E u := by
  let m := trivialModel I
  rw [terminalCode,output_eq]
  exact congrArg collect ((Fraction.interp K 0).recipe (Fraction.compatible (read E))
    m.family m.valid m.admiss u.val n u.property)

def elapsed (a : Micro K n) (t : Nat) :=
  a.1.1.code.elapsed t+a.1.2.code.elapsed t+a.2.1.code.elapsed t+a.2.2.code.elapsed t

def peak (a : Micro K n) (s : Nat) :=
  max (max (a.1.1.code.peak s) (a.1.2.code.peak s))
      (max (a.2.1.code.peak s) (a.2.2.code.peak s))+4

theorem duration (a : Micro K n) (t : Nat) (ht : 1≤t) : elapsed a t≤4*4^n*t := by
  have e (x : Word K 0 n) : x.code.elapsed t≤4^n*t := by
    have b := x.time
    rw [pow_zero,mul_one] at b
    exact (x.code.elapsed_le _ ht).trans (Nat.mul_le_mul_right _ b)
  have := e a.1.1
  have := e a.1.2
  have := e a.2.1
  have := e a.2.2
  rw [elapsed,mul_assoc]
  omega

theorem space (a : Micro K n) (s : Nat) : peak a s≤s+4*n+5 := by
  have e (x : Word K 0 n) : x.code.peak s≤s+4*n+1 := by
    have := x.space
    exact (x.code.peak_le _).trans (by omega)
  have := e a.1.1
  have := e a.1.2
  have := e a.2.1
  have := e a.2.2
  unfold peak
  omega

end ECDLP.Tate.Schedule.Lazy
