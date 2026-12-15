import Review.formal.BitScan

/-!
# Executing the five-track arithmetic control tables on stacks
All data movements, including the return trip of the head, are
single-symbol transfers. The flag is a one-symbol stack.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}

variable {w k : ℕ}

def flag (b : Bool) := [sym b]
def digit (d : Digit) : Symbol
  | .a => d.1
  | .b => d.2
  | _ => false

def initFlag (i : Sweep) := Prog.read fun c =>
  .put (sym (i.init.get (bit c))) ▷ₛ .under .start

def visit (i : Sweep) (a : Symbol) := Prog.read fun c =>
  .put (sym (i.cell (bit c) a).2) ▷ₛ .under (.put (i.cell (bit c) a).1)

def sweep (i : Sweep) := Prog.under (initFlag i) ▷ₛ .scan (visit i) ▷ₛ .swap ▷ₛ .rev

theorem visit_eq (i : Sweep) (a : Symbol) (b : Bool) (x : Strip) (s : Pile) :
    Fast (visit i a) (flag b::x::s) (flag (i.cell b a).2::((i.cell b a).1::x)::s) 7 := by
  unfold visit
  apply Fast.read _ (sym b) (i:=4)
  exact Fast.put _ [] _ ≫ₛ (Fast.put _ x s).under _

theorem sweepPass (i : Sweep) (b : Bool) (d : Tape Row w) (x : Strip) (s : Pile) :
    Fast (.scan (visit i)) (d.toList::flag b::x::s)
      (flag (i.pass b d).flag::((i.pass b d).tape.toList.reverse++x)::s) (12*w+3) := by
  induction d generalizing b x with
  | nil => exact Fast.scan_nil _ _
  | cons a d ih =>
    have q := Fast.scan_cons (visit_eq i a b x s) (ih _ _) rfl
    exact (q.equal (by simp [Sweep.pass,Tape.toList])).weaken (by omega)

theorem sweep_eq (i : Sweep) (a : Packed w) (s : Pile) :
    Fast (sweep i) (a.tape.toList::flag a.flag::s)
      ((i.execute a).tape.toList::flag (i.execute a).flag::s) (18*w+21) := by
  have h : Fast (initFlag i) (flag a.flag::s) (flag (i.init.get a.flag)::[]::s) 7 := by
    unfold initFlag
    apply Fast.read _ (sym _) (i:=4)
    exact Fast.put _ [] _ ≫ₛ (Fast.start s).under _
  have r := h.under _ ≫ₛ sweepPass i _ a.tape [] s ≫ₛ Fast.swap _ _ _ ≫ₛ Fast.rev _ _
  exact (r.equal (by simp [Sweep.execute])).weaken (by simp;omega)

def bundle : Code → Prog
  | [] => .skip
  | i::l => sweep i ▷ₛ bundle l

theorem bundle_eq (l : Code) (a : Packed w) (s : Pile) :
    Fast (bundle l) (a.tape.toList::flag a.flag::s)
      ((execute l a).tape.toList::flag (execute l a).flag::s) (l.length*(18*w+22)+1) := by
  induction l generalizing a with
  | nil => rw [List.length_nil,zero_mul];exact Fast.skip _
  | cons i l ih =>
    exact (sweep_eq i a s ≫ₛ ih _).weaken (by rw [List.length_cons,Nat.succ_mul l.length];omega)

def control (p : Body) := Prog.scan fun a => bundle (p (a .a,a .b))

theorem control_eq (p : Body) (short : Short p) (ds : List Digit) (a : Packed w) (s : Pile) :
    let y := ds.foldl (fun t d => execute (p d) t) a
    Fast (control p) (ds.map digit::a.tape.toList::flag a.flag::s)
      (y.tape.toList::flag y.flag::s) (ds.length*(200*(w+2))+3) := by
  induction ds generalizing a with
  | nil =>
    simp only [List.foldl_nil,List.length_nil,zero_mul,List.map_nil]
    exact Fast.scan_nil _ _
  | cons d l ih =>
    have v := Fast.scan_cons (w:=fun a => bundle (p (a .a,a .b))) (a:=digit d)
      (bundle_eq (p d) a s) (ih _) rfl
    have h := Nat.mul_le_mul_right (18*w+22) (short d)
    exact v.weaken (by rw [List.length_cons,Nat.succ_mul l.length];omega)

theorem process_eq (p : Body) (short : Short p) (d : Tape Digit k) (a : Packed w) (s : Pile) :
    let y := process p a d
    Fast (control p) (d.toList.reverse.map digit::a.tape.toList::flag a.flag::s)
      (y.tape.toList::flag y.flag::s) (k*(200*(w+2))+3) := by
  simpa only [List.length_reverse,Tape.length,process] using control_eq p short d.toList.reverse a s

end ECDLP.BitStacks

