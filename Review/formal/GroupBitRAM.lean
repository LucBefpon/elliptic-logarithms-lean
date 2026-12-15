import Review.formal.GroupBitLogic
import Review.formal.RAMMachine

/-!
The arithmetic dispatch in the uniform RAM admits a common polynomial
simulation by a fixed choice of bit sweeps. Neither the head table nor
the selected output component depends on the operand widths. Inputs
are presented as padded binary words, paired bits for the square root,
or a data-independent clock for gcd.
-/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false
open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion ECDLP.RAM

lemma Runs.post {w k t m : ℕ} {s : File w} {input : Tape Digit k} {p : Body}
    {P Q : File w → Prop} (run : Runs p s input t m P) (h : ∀ f, P f → Q f) :
    Runs p s input t m Q := by
  obtain ⟨z,e,a⟩ := run.output
  exact ⟨⟨z,e,h _ a⟩,run.space⟩

inductive Exit
  | word (r : Reg)
  | flag
  | opposite

def Exit.result {w : ℕ} : Exit → File w → ℕ
  | .word r, s => (s.reg r).read
  | .flag, s => s.flag.toNat
  | .opposite, s => (!s.flag).toNat

def exit : Op → Exit
  | .add | .sub => .word .t
  | .mul | .div | .gcd => .word .a
  | .mod | .sqrt | .log2 => .word .b
  | .lt | .eq => .flag
  | .le => .opposite

def body : Op → Body
  | .add => add
  | .sub => subtract
  | .mul => times
  | .div | .mod => safeDivision
  | .sqrt => root
  | .log2 => logarithm
  | .gcd => Euclidean.tape
  | .lt | .le => compare
  | .eq => isEqual

structure Setup where
  {w len : ℕ}
  file : File w
  input : Tape Digit len

def setup (o : Op) (k x y : ℕ) : Setup :=
  match o with
  | .add | .sub | .lt | .eq => ⟨load (k+2) x y 0, unit (false,false)⟩
  | .le => ⟨load (k+2) y x 0, unit (false,false)⟩
  | .mul => ⟨load (bank k) 0 x 0, binary (k+1) y⟩
  | .div | .mod => ⟨load (bank k) 0 0 y, binary (k+1) x⟩
  | .sqrt => ⟨load (bank k) 0 0 0, quaternary (k+1) x⟩
  | .log2 => ⟨load (bank k) 0 0 0, binary (k+1) x⟩
  | .gcd => ⟨load (k+2) x y 0, Euclidean.series (k+2) (2*k+2)⟩

def cost (k : ℕ) := 4096*(k+1)^3
def live (k : ℕ) := 1024*(k+1)^2

theorem budget (k : ℕ) :
    (tick (k+2) ≤ cost k ∧ cells (k+2) ≤ live k) ∧
    (2*Binary.scanCap k ≤ cost k ∧ scratch k ≤ live k) ∧
    (Machine.steps (Euclidean.count k) (k+2) ≤ cost k ∧
       Machine.space (Euclidean.count k) (k+2) ≤ live k) := by
  unfold tick cells Machine.steps Machine.space Binary.scanCap Euclidean.count cost live scratch
  have t := Nat.zero_le (k^3)
  have u := Nat.zero_le (k^2)
  have v := Nat.zero_le k
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> nlinarith only [t,u,v]

theorem arithmetic (o : Op) {x y k : ℕ} (h : Fits x k) (g : Fits y k) :
    Runs (body o) (setup o k x y).file (setup o k x y).input (cost k) (live k)
      (fun s => (exit o).result s=o.run x y) := by
  obtain ⟨⟨atime,aspace⟩,⟨btime,bspace⟩,ctime,cspace⟩ := budget k
  have ha : x < 2^(k+2) := Binary.high (h.up (by omega))
  have hb : y < 2^(k+2) := Binary.high (g.up (by omega))
  cases o with
  | add =>
    have cap : x+y < 2^(k+2) := by
      have u := Binary.high h
      have v := Binary.high g
      rw [Nat.pow_succ]; omega
    exact (add_bound cap).weaken atime aspace
  | sub => exact (subtract_bound ha hb).weaken atime aspace
  | mul => exact (times_bound h g).weaken btime bspace
  | div => exact ((safe_bound h g).weaken btime bspace).post (fun _ p => congrArg Prod.fst p)
  | mod => exact ((safe_bound h g).weaken btime bspace).post (fun _ p => congrArg Prod.snd p)
  | sqrt => exact ((root_bound h).weaken btime bspace).post (fun _ p => congrArg Prod.fst p)
  | log2 => exact (log_bound h).weaken btime bspace
  | gcd => exact (Euclidean.gcd_bound h g).weaken ctime cspace
  | lt => exact ((compare_bound ha hb).weaken atime aspace).post (fun _ p => congrArg Bool.toNat p)
  | le =>
    refine ((compare_bound hb ha).weaken atime aspace).post ?_
    intro s p
    change (!s.flag).toNat = (decide (x≤y)).toNat
    unfold signals at p
    rw [p]
    by_cases e : x≤y
    · simp [e,Nat.not_lt.mpr e]
    · simp [e,Nat.lt_of_not_ge e]
  | eq => exact ((isEqual_bound ha hb).weaken atime aspace).post (fun _ p => congrArg Bool.toNat p)

open ECDLP.Parameters

theorem simulate (o : Op) (x y : ℕ) :
    let k := max (bits x) (bits y)
    Runs (body o) (setup o k x y).file (setup o k x y).input (cost k) (live k)
      (fun s => (exit o).result s=o.run x y) := by
  have h : Fits x (bits x) := (Nat.le_succ _).trans (Parameters.floor x)
  have g : Fits y (bits y) := (Nat.le_succ _).trans (Parameters.floor y)
  exact arithmetic o (h.up (le_max_left ..)) (g.up (le_max_right ..))

end ECDLP.GroupReduction.BitMachine

