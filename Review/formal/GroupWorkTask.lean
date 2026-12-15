import Review.formal.GroupWorkBill
import Review.formal.GroupTraceProgram

/-!
Lazy auxiliary programs with explicit charges between decisions. A bound
is valid for every return value of the inversion routine. No symbolic
execution of both branches is part of the implementation.
-/
namespace ECDLP.GroupReduction.Work
open Trace

inductive Task (A B : Type*) where
  | done : B → Task A B
  | ask : A → (Option A → Task A B) → Task A B
  | spend : ℕ → Task A B → Task A B

namespace Task
variable {A B C : Type*} {t s u v n q : ℕ}

def bind (p : Task A B) (f : B → Task A C) : Task A C :=
  match p with
  | .done x => f x
  | .ask h k => .ask h fun a => (k a).bind f
  | .spend t r => .spend t (r.bind f)

def erase : Task A B → Program A B
  | .done x => .done x
  | .ask h k => .ask h fun a => (k a).erase
  | .spend _ r => r.erase

def perform (a : Bill B) : Task A B := .spend a.ticks (.done a.value)

def Bound : Task A B → ℕ → ℕ → Prop
  | .done _, _, _ => True
  | .ask _ k, t, n => 8≤t ∧ 0<n ∧ ∀ a, (k a).Bound (t-8) (n-1)
  | .spend u r, t, n => u≤t ∧ r.Bound (t-u) n

lemma erase_bind (p : Task A B) (f : B → Task A C) :
    (p.bind f).erase = p.erase.bind (fun x => (f x).erase) := by
  induction p with
  | done => rfl
  | ask h k ih => simp only [bind,erase,Program.bind,ih]
  | spend t r ih => exact ih

lemma Bound.mono {p : Task A B} (h : p.Bound t n) (time : t≤s) (questions : n≤q) :
    p.Bound s q := by
  induction p generalizing t s n q with
  | done => trivial
  | ask g k ih =>
    rw [Bound] at h ⊢
    exact ⟨h.1.trans time,h.2.1.trans_le questions,
      fun x => ih x (h.2.2 x) (by omega) (by omega)⟩
  | spend u r ih =>
    rw [Bound] at h ⊢
    exact ⟨h.1.trans time,ih h.2 (by omega) questions⟩

lemma Bound.bind {p : Task A B} {f : B → Task A C}
    (h : p.Bound t n) (next : ∀ x, (f x).Bound s q) :
    (p.bind f).Bound (t+s) (n+q) := by
  induction p generalizing t n with
  | done x => exact (next x).mono (by omega) (by omega)
  | ask g k ih =>
    rw [Bound] at h
    rw [Task.bind,Bound]
    obtain ⟨low,pos,more⟩ := h
    exact ⟨by omega, by omega, fun x => (ih x (more x)).mono (by omega) (by omega)⟩
  | spend u r ih =>
    rw [Bound] at h
    rw [Task.bind,Bound]
    obtain ⟨low,more⟩ := h
    exact ⟨by omega,(ih more).mono (by omega) le_rfl⟩

def execute (solve : A → List A → Bill (Option A)) (p : Task A B) (J : List A) :
    Bill (B × List A) :=
  match p with
  | .done x => .atom (x,J) 1
  | .spend t r => (r.execute solve J).pay t
  | .ask h k =>
    ((solve h J).next fun a =>
      match a with
      | none => (k none).execute solve (h::J)
      | some x => (k (some x)).execute solve J).pay 8

lemma execute_bound {solve : A → List A → Bill (Option A)} {plain : A → List A → Option A}
    {p : Task A B} {J : List A} (ok : p.Bound t n) (limit : J.length+n ≤ q)
    (cost : ∀ h X, X.length ≤ q → Within (solve h X) (plain h X) s) :
    Within (p.execute solve J) (p.erase.run plain J) (t+n*s+1) := by
  induction p generalizing t n J with
  | done x => exact (Within.atom ..).weaken (by omega)
  | spend u r ih =>
    rw [Bound] at ok
    obtain ⟨low,more⟩ := ok
    rw [execute,erase]
    exact ((ih more limit).pay u).weaken (by omega)
  | ask h k ih =>
    rw [Bound] at ok
    obtain ⟨low,pos,more⟩ := ok
    rw [execute,erase,Program.run]
    refine Within.weaken (Within.pay (Within.next (cost h J (by omega))
      (s:=(t-8)+(n-1)*s+1) ?_) 8) ?_
    · cases plain h J with
      | none => exact ih none (more _) (by rw [List.length_cons]; omega)
      | some x => exact ih (some x) (more _) (by omega)
    · have e := Nat.succ_mul (n-1) s
      rw [show (n-1).succ=n by omega] at e
      omega

end Task

structure Implements {A B : Type*} (task : Task A B) (plain : Program A B)
    (t n : ℕ) : Prop where
  erase : task.erase = plain
  bound : task.Bound t n

namespace Implements
variable {A B C : Type*} {t s n q : ℕ} {p : Task A B} {plain : Program A B}

lemma done (x : B) : Implements (A:=A) (.done x) (.done x) 0 0 := ⟨rfl,trivial⟩

lemma perform {p : Bill B} {x : B} (h : Within p x t) :
    Implements (A:=A) (.perform p) (.done x) t 0 := by
  refine ⟨?_, h.ticks, trivial⟩
  exact congrArg Program.done h.value

lemma ask {g : A} {k : Option A → Task A B} {f : Option A → Program A B}
    (h : ∀ a, Implements (k a) (f a) t n) :
    Implements (.ask g k) (.ask g f) (t+8) (n+1) := by
  refine ⟨?_,by omega,by omega,?_⟩
  · simp only [Task.erase,(h _).erase]
  · intro a
    simpa using (h a).bound

lemma weaken (h : Implements p plain t n) (time : t≤s) (questions : n≤q) :
    Implements p plain s q := ⟨h.erase,h.bound.mono time questions⟩

lemma spend (h : Implements p plain t n) (s : ℕ) :
    Implements (.spend s p) plain (s+t) n := by
  refine ⟨h.erase,Nat.le_add_right _ _,?_⟩
  simpa using h.bound

lemma bind (h : Implements p plain t n) {f : B → Task A C} {g : B → Program A C}
    (next : ∀ x, Implements (f x) (g x) s q) :
    Implements (p.bind f) (plain.bind g) (t+s) (n+q) := by
  refine ⟨?_,h.bound.bind fun x => (next x).bound⟩
  rw [Task.erase_bind,h.erase]
  exact congrArg _ (funext fun x => (next x).erase)

lemma thenCalc {p : Bill B} {x : B} (h : Within p x t)
    {f : B → Task A C} {g : Program A C}
    (next : Implements (f x) g s q) :
    Implements ((Task.perform p).bind f) g (t+s) q := by
  have cert : Implements (f p.value) g s q := h.value.symm ▸ next
  exact (cert.spend p.ticks).weaken (Nat.add_le_add_right h.ticks _) le_rfl

end Implements
end ECDLP.GroupReduction.Work
