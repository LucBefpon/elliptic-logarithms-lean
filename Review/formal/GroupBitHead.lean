import Review.formal.GroupBitRegister

/-!
Small-step semantics. A head operation consumes or produces one row of
five bits, or dispatches a fixed instruction or input pair. Both the
outward sweep and the entire return journey are charged. There is no
arithmetic, address lookup or unbounded jump in the transition function.
-/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false

inductive Mode where
  | dispatch
  | forward (i : Sweep)
  | back

structure Machine where
  mode : Mode
  input : List Digit
  todo : Code
  left : List Row
  right : List Row
  flag : Bool

namespace Machine

def step (p : Body) : Machine → Machine
  | ⟨.dispatch, [], [], l,r,f⟩ => ⟨.dispatch, [], [], l,r,f⟩
  | ⟨.dispatch, d::ds, [], l,r,f⟩ => ⟨.dispatch,ds,p d,l,r,f⟩
  | ⟨.dispatch, ds, i::is,l,r,f⟩ => ⟨.forward i,ds,is,l,r,i.init.get f⟩
  | ⟨.forward i,ds,is,l,a::r,f⟩ =>
    let z := i.cell f a
    ⟨.forward i,ds,is,z.1::l,r,z.2⟩
  | ⟨.forward _,ds,is,l,[],f⟩ => ⟨.back,ds,is,l,[],f⟩
  | ⟨.back,ds,is,a::l,r,f⟩ => ⟨.back,ds,is,l,a::r,f⟩
  | ⟨.back,ds,is,[],r,f⟩ => ⟨.dispatch,ds,is,[],r,f⟩

def run (p : Body) : ℕ → Machine → Machine
  | 0, x => x
  | t+1, x => run p t (step p x)

theorem run_add (p : Body) (a b : ℕ) (x : Machine) :
    run p (a+b) x = run p b (run p a x) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add,run]
  | succ a ih => rw [Nat.succ_add,run,ih]; rfl

theorem run_succ (p : Body) (t : ℕ) (x : Machine) :
    run p (t+1) x = step p (run p t x) := run_add p t 1 x

variable {w k : ℕ}

def atStart (s : Packed w) (ds : List Digit) (cs : Code) : Machine :=
  ⟨.dispatch,ds,cs,[],s.tape.toList,s.flag⟩

def start (s : Packed w) (x : Tape Digit k) := atStart s x.toList.reverse []
def done (s : Packed w) := atStart s [] []

theorem forward (p : Body) (i : Sweep) (ds : List Digit) (cs : Code)
    (f : Bool) (x : Tape Row w) (l : List Row) :
    run p w ⟨.forward i,ds,cs,l,x.toList,f⟩ =
      ⟨.forward i,ds,cs,(i.pass f x).tape.toList.reverse ++ l,[],(i.pass f x).flag⟩ := by
  induction x generalizing f l with
  | nil => rfl
  | cons a x ih =>
    rw [run,Tape.toList,step,ih]
    simp [Sweep.pass,Tape.toList]

theorem back (p : Body) (ds : List Digit) (cs : Code)
    (f : Bool) (l r : List Row) :
    run p l.length ⟨.back,ds,cs,l,r,f⟩ =
      ⟨.back,ds,cs,[],l.reverse ++ r,f⟩ := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,run,step,ih]
    simp

def sweepTime (w : ℕ) := 2*w+3

theorem one (p : Body) (s : Packed w) (ds : List Digit) (i : Sweep) (cs : Code) :
    run p (sweepTime w) (atStart s ds (i::cs)) = atStart (i.execute s) ds cs := by
  rw [show sweepTime w = (w+1)+(w+1)+1 by unfold sweepTime; omega]
  rw [run_succ,run_add]
  rw [show run p (w+1) (atStart s ds (i::cs)) =
      run p w ⟨.forward i,ds,cs,[],s.tape.toList,i.init.get s.flag⟩ by cases ds <;> rfl,
    forward,List.append_nil]
  let y := i.execute s
  have h := back p ds cs y.flag y.tape.toList.reverse []
  rw [List.length_reverse,Tape.length,List.reverse_reverse,List.append_nil] at h
  change step p (run p (w+1) ⟨.forward i,ds,cs,y.tape.toList.reverse,[],y.flag⟩) =
    atStart y ds cs
  rw [run,step,h]
  rfl

theorem instructions (p : Body) (s : Packed w) (ds : List Digit) (cs : Code) :
    run p (cs.length*sweepTime w) (atStart s ds cs) = atStart (execute cs s) ds [] := by
  induction cs generalizing s with
  | nil => rw [List.length_nil,Nat.zero_mul,run]; rfl
  | cons i cs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,run_add,one,ih]
    rfl

def time (p : Body) (w : ℕ) : List Digit → ℕ
  | [] => 0
  | d::ds => 1+(p d).length*sweepTime w+time p w ds

theorem digits (p : Body) (s : Packed w) (ds : List Digit) :
    run p (time p w ds) (atStart s ds []) =
      done (ds.foldl (fun f d => execute (p d) f) s) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [time,run_add,run_add]
    change run p _ (run p ((p d).length*sweepTime w) (atStart s ds (p d))) = _
    rw [instructions,ih]
    rfl

theorem process (p : Body) (s : Packed w) (x : Tape Digit k) :
    run p (time p w x.toList.reverse) (start s x) =
      done (BitMachine.process p s x) :=
  digits _ _ _

theorem stable (p : Body) (s : Packed w) (t : ℕ) :
    run p t (done s) = done s := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem padded (p : Body) (s : Packed w) (x : Tape Digit k)
    {t : ℕ} (fuel : time p w x.toList.reverse ≤ t) :
    run p t (start s x) = done (BitMachine.process p s x) := by
  rw [← Nat.add_sub_of_le fuel,run_add,process,stable]

end Machine

end ECDLP.GroupReduction.BitMachine

