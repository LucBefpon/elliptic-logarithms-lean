import Review.formal.PostTravel

/-!
# The single-tape control table
There is no arithmetic on positions here. The seek phase looks for a
blank on one fixed track, the return phases look for the boundary mark.
The halting pass moves the output to the input track.
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
open ECDLP.BitStacks (Symbol Strip)
open ECDLP.BitStacks.FiniteControl (File single Machine Op cells)
variable {k n i j l m N : ℕ}
variable {A : Machine} {q r : A.Q} {v : File A.k}

inductive Stage
  | ready | seek | top | back | emit | advance | rewind | done
  deriving DecidableEq, Inhabited

instance : Finite Stage := by
  let code : Stage → Fin 8
    | .ready => 0
    | .seek => 1
    | .top => 2
    | .back => 3
    | .emit => 4
    | .advance => 5
    | .rewind => 6
    | .done => 7
  exact Finite.of_injective code (by intro a b p; cases a <;> cases b <;> first | rfl | simp [code] at p)

theorem alphabet (k : ℕ) : Finite (Letter k) := by
  let := ECDLP.BitStacks.FiniteControl.registers
  infer_instance

structure State (A : Machine) where
  stage : Stage
  q : A.Q

instance (A : Machine) : Inhabited (State A) := ⟨⟨.ready,A.start⟩⟩
instance (A : Machine) : Finite (State A) :=
  Finite.of_injective (fun s => (s.stage,s.q))
    (by rintro ⟨a,x⟩ ⟨b,y⟩ h; cases h; rfl)

def target (A : Machine) (q : A.Q) : Fin A.k :=
  match A.cmd q with
  | .inspect j _ | .put j _ _ | .pop j _ => j
  | _ => A.input

abbrev Act (A : Machine) := State A × TM0.Stmt (Letter A.k)

def first (A : Machine) (q : A.Q) (a : Letter A.k) : Act A :=
  match A.cmd q with
  | .halt => (⟨.emit,q⟩,.move .right)
  | .jump z => (⟨.ready,z⟩,.write a)
  | _ => (⟨.seek,q⟩,.move .right)

def found (A : Machine) (q : A.Q) (a : Letter A.k) : Act A :=
  match A.cmd q with
  | .put j b z => (⟨.back,z⟩,.write (a.1,Function.update a.2 j (some b)))
  | _ => (⟨.top,q⟩,.move .left)

def inspect (A : Machine) (q : A.Q) (a : Letter A.k) : Act A :=
  match A.cmd q with
  | .inspect j f => (⟨.back,f (a.2 j)⟩,.write a)
  | .pop j z => (⟨.back,z⟩,.write (a.1,Function.update a.2 j none))
  | _ => (⟨.back,q⟩,.write a)

def table (A : Machine) : TM0.Machine (Letter A.k) (State A)
  | ⟨.ready,q⟩,a => some (first A q a)
  | ⟨.seek,q⟩,a =>
    if (a.2 (target A q)).isSome then some (⟨.seek,q⟩,.move .right) else some (found A q a)
  | ⟨.top,q⟩,a => some (inspect A q a)
  | ⟨.back,q⟩,a =>
    if a.1 then some (⟨.ready,q⟩,.write a) else some (⟨.back,q⟩,.move .left)
  | ⟨.emit,q⟩,a =>
    match a.2 (A.output q) with
    | none => some (⟨.rewind,q⟩,.move .left)
    | some b => some (⟨.advance,q⟩,.write (one A.input b))
  | ⟨.advance,q⟩,_ => some (⟨.emit,q⟩,.move .right)
  | ⟨.rewind,q⟩,a =>
    if a.1 then some (⟨.done,q⟩,.write a) else some (⟨.rewind,q⟩,.move .left)
  | ⟨.done,_⟩,_ => none

abbrev Walk (A : Machine) := Travel (table A)

theorem seek (q : A.Q) (v : File A.k) (a : Fin A.k) (h : target A q = a)
    (p : cells v ≤ N) (r : n ≤ (v a).length) :
    Walk A (N+1) (body v) 1 ⟨.seek,q⟩ (body v) (n+1) ⟨.seek,q⟩ n := by
  induction n with
  | zero => exact Travel.nil (by omega)
  | succ n ih =>
    have z := length_le v a
    have y := ih (by omega)
    refine y.thenDo (Travel.right (by omega) ?_)
    obtain ⟨b,w⟩ := inside v a r
    change table A _ (false,body v n) = _
    rw [table,h]
    simp only [w,Option.isSome_some,ite_true]

theorem back (q : A.Q) (g : Grid A.k) (a : i ≤ N+1) :
    Walk A (N+1) g i ⟨.back,q⟩ g 0 ⟨.ready,q⟩ (i+1) := by
  induction i with
  | zero => exact Travel.same a rfl
  | succ i ih =>
    exact ((Travel.left a (by rfl)).thenDo (ih (by omega))).grow (by omega)

theorem rewind (q : A.Q) (g : Grid A.k) (a : i ≤ N+1) :
    Walk A (N+1) g i ⟨.rewind,q⟩ g 0 ⟨.done,q⟩ (i+1) := by
  induction i with
  | zero => exact Travel.same a rfl
  | succ i ih =>
    exact ((Travel.left a (by rfl)).thenDo (ih (by omega))).grow (by omega)

end ECDLP.Post

