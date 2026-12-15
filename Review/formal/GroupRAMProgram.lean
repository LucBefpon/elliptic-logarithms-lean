import Review.formal.GroupRAMSolver
import Review.formal.GroupTraceTrial

/-!
Realization rules for a deterministic path in a conditional inversion
program. A failed inversion prepends exactly one ideal generator.
The semantics never evaluates all possible answer trees.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open GroupReduction.Trace

theorem run_bind {A B C : Type} (p : Program A B) (f : B → Program A C)
    (s : A → List A → Option A) (J : List A) :
    (p.bind f).run s J = (f (p.run s J).1).run s (p.run s J).2 := by
  induction p generalizing J with
  | done => rfl
  | ask x k ih =>
    rw [Program.bind,Program.run,Program.run]
    cases s x J with
    | none => exact ih none (x::J)
    | some t => exact ih (some t) J

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
  {A : RingCode ι} {s : Inverter A} {J : ∀ i, List (A.R i)}
  {T U : ι → Type} {code : ∀ i, T i → Data} {out : ∀ i, U i → Data}

def RingCode.runData (A : RingCode ι) {T : ι → Type} (code : ∀ i, T i → Data)
    (i : ι) (v : T i × List (A.R i)) : Data :=
  .pair (code i v.1) (seqData (A.enc i) v.2)

abbrev RunE (e : Env ι) (A : RingCode ι) (s : Inverter A) {T : ι → Type}
    (code : ∀ i, T i → Data) (p : ∀ i, Program (A.R i) (T i))
    (J : ∀ i, List (A.R i)) :=
  Build e (fun i => A.runData code i ((p i).run (s i) (J i)))

namespace RunE
variable {p q : ∀ i, Program (A.R i) (T i)}

theorem change (a : RunE e A s code p J) (h : ∀ i, p i=q i) : RunE e A s code q J :=
  funext h ▸ a

theorem done {x : ∀ i, T i} (a : Build e (fun i => code i (x i))) (b : SeqE e A.enc J) :
    RunE e A s code (fun i => .done (x i)) J := a.pair b

theorem result (a : RunE e A s code p J) :
    Build e (fun i => code i ((p i).run (s i) (J i)).1) := a.fst

theorem ideal (a : RunE e A s code p J) :
    SeqE e A.enc (fun i => ((p i).run (s i) (J i)).2) := a.snd

theorem bind (_a : RunE e A s code p J) (f : ∀ i, T i → Program (A.R i) (U i))
    (b : RunE e A s out (fun i => f i ((p i).run (s i) (J i)).1)
      (fun i => ((p i).run (s i) (J i)).2)) :
    RunE e A s out (fun i => (p i).bind (f i)) J :=
  b.congr fun _ => by rw [run_bind]

theorem ite (h : ι → Prop) [DecidablePred h] (test : BoolE e (fun i => decide (h i)))
    (a : RunE e A s code p J) (b : RunE e A s code q J) :
    RunE e A s code (fun i => if h i then p i else q i) J :=
  (Build.ite h test a b).congr fun i => by by_cases u : h i <;> simp [u]

end RunE

theorem SolverE.ask (P : SolverE e A s) {x : ∀ i, A.R i}
    (a : ElemE e A x) (b : SeqE e A.enc J)
    (f : ∀ i, Option (A.R i) → Program (A.R i) (T i))
    (no : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      SeqE d (A.atMap r).enc (fun j => x (r j)::J (r j)) →
      RunE d (A.atMap r) (fun j => s (r j)) (fun j => code (r j))
        (fun j => f (r j) none) (fun j => x (r j)::J (r j)))
    (yes : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ y : ∀ j, A.R (r j), ElemE d (A.atMap r) y →
      SeqE d (A.atMap r).enc (fun j => J (r j)) →
      RunE d (A.atMap r) (fun j => s (r j)) (fun j => code (r j))
        (fun j => f (r j) (some (y j))) (fun j => J (r j))) :
    RunE e A s code (fun i => .ask (x i) (f i)) J := by
  let v := fun i => s i (x i) (J i)
  let flag := fun i => (v i).isNone=true
  have t : OptionalE e A v := P.solve (Over.refl e) a b
  have c : BoolE e (fun i => decide (flag i)) :=
    (t.tag.eq (NatE.lit _ 0)).congr fun i => by unfold flag; cases v i <;> rfl
  refine Build.branch flag c ?_ ?_
  · let w := Over.restrict e flag
    refine (no w ((b.cons (x:=x) a).over w)).congr fun j => ?_
    have h : s j.val (x j.val) (J j.val)=none := Option.isNone_iff_eq_none.mp j.property
    rw [Program.run,h]
    rfl
  · let w := Over.restrict e (fun i => ¬flag i)
    let y := fun j : {i // ¬flag i} => (v j.val).getD 0
    have u (j : {i // ¬flag i}) : v j.val = some (y j) := by
      have h := j.property
      unfold flag at h
      unfold y
      cases q : v j.val with
      | none => exact (h (by rw [q]; rfl)).elim
      | some _ => rfl
    have z : ElemE _ (A.atMap Subtype.val) y :=
      ((t.lift w).getSecond).congr fun j => by rw [u j]; rfl
    refine (yes w y z (b.over w)).congr fun j => ?_
    have h : s j.val (x j.val) (J j.val)=some (y j) := u j
    rw [Program.run,h]
    rfl

end ECDLP.RAM
