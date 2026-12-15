import Review.formal.TateRAMScan
import Review.formal.TateExecCoefficient

/-!
# Fixed-program access to scalar instruction results

These predicates concern the mathematical value of the given instruction
family. A proof constructs one program in the first-order RAM language.
No allocation of a `Code` object by that program is assumed.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {p : ι → Prime} {n : ι → ℕ}

structure CodeE (e : Env ι) {p : ι → Prime} (a : ∀ i, Code (p i).K) : Prop where
  run : Elem e (fun i => (a i).run)

namespace CodeE
variable {a b : ∀ i, Code (p i).K}

theorem lift (h : CodeE e a) (w : Over e f r) : CodeE f (fun j => a (r j)) :=
  ⟨h.run.lift w⟩

theorem congr (h : CodeE e a) (m : ∀ i, a i=b i) : CodeE e b := funext m ▸ h

theorem read {x : ∀ i, (p i).K} (h : Elem e x) :
    CodeE e (fun i => Code.read (x i)) := ⟨h⟩

theorem neg (h : CodeE e a) :
    CodeE e (fun i => Code.unary .neg (a i)) := ⟨h.run.neg⟩

theorem inv (h : CodeE e a) :
    CodeE e (fun i => Code.unary .inv (a i)) := ⟨h.run.inv⟩

theorem pow (h : CodeE e a) (len : NatE e n) (time : Subexp e.s n) :
    CodeE e (fun i => Code.unary (.pow (n i)) (a i)) := ⟨h.run.pow len time⟩

theorem powNat (h : CodeE e a) (k : ℕ) :
    CodeE e (fun i => Code.unary (.pow k) (a i)) := ⟨h.run.powNat k⟩

theorem add (h : CodeE e a) (k : CodeE e b) :
    CodeE e (fun i => Code.binary .add (a i) (b i)) := ⟨h.run.add k.run⟩

theorem sub (h : CodeE e a) (k : CodeE e b) :
    CodeE e (fun i => Code.binary .sub (a i) (b i)) := ⟨h.run.sub k.run⟩

theorem mul (h : CodeE e a) (k : CodeE e b) :
    CodeE e (fun i => Code.binary .mul (a i) (b i)) := ⟨h.run.mul k.run⟩

theorem ite (c : ι → Prop) [DecidablePred c] (h : BoolE e (fun i => decide (c i)))
    (x : CodeE e a) (y : CodeE e b) :
    CodeE e (fun i => if c i then a i else b i) :=
  ⟨(Elem.ite _ h x.run y.run).congr (by intro i; split <;> rfl)⟩

theorem branch (m : PrimeE e p) (c : ι → Prop) [DecidablePred c]
    (h : BoolE e (fun i => decide (c i)))
    (x : CodeE (e.pull (Subtype.val : {i // c i} → ι)) (fun i => a i.val))
    (y : CodeE (e.pull (Subtype.val : {i // ¬c i} → ι)) (fun i => a i.val)) :
    CodeE e a := ⟨Elem.branch m c h x.run y.run⟩

theorem sum (m : PrimeE e p) (len : NatE e n) (time : Subexp e.s n)
    (x : ∀ i, Fin (n i) → Code (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, Fin (n (r v)), NatE f (fun v => (j v).val) →
        CodeE f (fun v => x (r v) (j v))) :
    CodeE e (fun i => Code.loop false (n i) (x i)) :=
  ⟨m.sum len time (fun i j => (x i j).run) (fun w j h => (body w j h).run)⟩

theorem prod (m : PrimeE e p) (len : NatE e n) (time : Subexp e.s n)
    (x : ∀ i, Fin (n i) → Code (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, Fin (n (r v)), NatE f (fun v => (j v).val) →
        CodeE f (fun v => x (r v) (j v))) :
    CodeE e (fun i => Code.loop true (n i) (x i)) :=
  ⟨m.prod len time (fun i j => (x i j).run) (fun w j h => (body w j h).run)⟩

theorem scan (m : PrimeE e p) (x : ∀ i, (p i).Kˣ → Code (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ z : ∀ v, (p (r v)).Kˣ, Elem f (fun v => (z v).val) →
        CodeE f (fun v => x (r v) (z v))) :
    CodeE e (fun i => Code.scan (x i)) :=
  ⟨m.scan (fun i j => (x i j).run) (fun w j h => (body w j h).run)⟩

theorem extract (m : PrimeE e p) (idx : NatE e n)
    (x : ∀ i, (p i).K → Code (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ z : ∀ v, (p (r v)).K, Elem f z → CodeE f (fun v => x (r v) (z v))) :
    CodeE e (fun i => Exec.Stream.extract (p i).q (x i) (n i)) := by
  apply neg
  apply scan m
  intro κ f r w z hz
  have k := ((m.lift w).q.sub (NatE.lit f 1)).sub (idx.lift w)
  exact ((read hz).pow k ((m.lift w).time.down (fun _ => (Nat.sub_le ..).trans (Nat.sub_le ..)))).mul
    (body w _ hz)

theorem eval (h : CodeE e a) : Elem e (fun i => Exec.eval (a i)) :=
  h.run.congr (fun _ => (Exec.eval_eq _).symm)

end CodeE
end ECDLP.Tate.Uniform
