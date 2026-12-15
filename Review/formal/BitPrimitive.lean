import Review.formal.BitDispatch

/-!
# Natural arithmetic with no unit-price integer operations
The entire excursion starts with two canonical binary strings and
returns one. Even the clock, padding and normalization use stack code.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM

def boolCode (f : Bool → Bool) := Prog.read fun a =>
  if f (bit a) then .put (sym true) else .skip

theorem bool_eq (f : Bool → Bool) (b : Bool) (s : Pile) :
    Fast (boolCode f) (flag b::s) (num (f b).toNat::s) 4 := by
  unfold boolCode
  apply Fast.read _ (sym b) (i:=1)
  rw [bit_sym,num_flag]
  split
  · exact Fast.put _ [] _
  · exact Fast.skip _

def project : Exit → Prog
  | .word r => .under .erase ▷ₛ .map (fun a => sym (a r)) ▷ₛ .trim
  | .flag => .erase ▷ₛ boolCode id
  | .opposite => .erase ▷ₛ boolCode (!·)

theorem project_eq {w : ℕ} (e : Exit) (z : Packed w) (s : Pile) :
    Fast (project e) (z.tape.toList::flag z.flag::s)
      (num (e.result z.view)::s) (30*w+48) := by
  cases e with
  | flag | opposite =>
    simp only [project]
    apply Fast.weaken
    · exact Fast.erase _ _ ≫ₛ bool_eq _ z.flag s
    · rw [Tape.length]; omega
  | word r =>
    have h := (Fast.erase (flag z.flag) s).under z.tape.toList ≫ₛ
      Fast.map (fun a => sym (a r)) _ _ ≫ₛ Fast.trim _ _
    refine (h.equal ?_).weaken ?_
    · have v := trim_word (z.view.reg r)
      simp only [Packed.view,Tape.list_map,List.map_map,Function.comp_def] at v
      exact congrArg (· :: s) v
    · simp only [flag,List.length_map,List.length_cons,List.length_nil,Tape.length]
      omega

theorem done_inj {w : ℕ} {a b : Packed w} (h : Machine.done a = Machine.done b) : a=b := by
  have t : a.tape.toList=b.tape.toList := congrArg Machine.right h
  have f : a.flag=b.flag := congrArg Machine.flag h
  have q := Tape.ext t
  cases a
  cases b
  congr

theorem computed (o : Op) (x y : ℕ) :
    let k := BitStacks.width x y
    let z := setup o k x y
    (exit o).result (process (body o) z.file.store z.input).view = o.run x y := by
  let k := BitStacks.width x y
  let z := setup o k x y
  have h := arithmetic o (k:=k) (x:=x) (y:=y) (below x y).1.le (below x y).2.le
  obtain ⟨a,p,v⟩ := h.output
  let t := Machine.time (body o) z.w z.input.toList.reverse
  have r : Machine.run (body o) t (Machine.start z.file.store z.input) =
      Machine.done (process (body o) z.file.store z.input) := Machine.process _ _ _
  have eq : Machine.done a = Machine.done (process (body o) z.file.store z.input) := by
    calc
      _ = Machine.run (body o) (cost k+t) (Machine.start z.file.store z.input) := by
        rw [Machine.run_add,p,Machine.stable]
      _ = _ := by rw [Nat.add_comm,Machine.run_add,r,Machine.stable]
  change (exit o).result (process (body o) z.file.store z.input).view = _
  rw [←done_inj eq]
  exact v

def arithmeticCode (o : Op) := launch o ▷ₛ control (body o) ▷ₛ project (exit o)

def fee (k : ℕ) := 16384*(k+1)^3

theorem fee_mono {i j : ℕ} (h : i ≤ j) : fee i ≤ fee j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

theorem fee_ok {w l k : ℕ} (v : w ≤ 2*k+6) (h : l ≤ (k+3)*(2*k+2)) :
    1024*(k+1)^2+(l*(200*(w+2))+3+(30*w+48)+1)+1 ≤ fee k := by
  have u := Nat.mul_le_mul h (Nat.mul_le_mul_left 200 (Nat.add_le_add_right v 2))
  have a := Nat.mul_le_mul_left 30 v
  unfold fee
  have b := Nat.zero_le (k^3)
  have c := Nat.zero_le (k^2)
  have d := Nat.zero_le k
  nlinarith only [u,a,b,c,d]

theorem arithmetic_eq (o : Op) (x y : ℕ) (s : Pile) :
    Fast (arithmeticCode o) (num x::num y::s) (num (o.run x y)::s) (fee (BitStacks.width x y)) := by
  let k := BitStacks.width x y
  let z := setup o k x y
  have h := launch_eq o x y s ≫ₛ process_eq (body o) (short o) z.input z.file.store s ≫ₛ
    project_eq (exit o) _ _
  exact (h.equal (congrArg (fun n => num n::s) (computed o x y))).weaken
    (fee_ok (dims o k x y).1 (dims o k x y).2)

end ECDLP.BitStacks

