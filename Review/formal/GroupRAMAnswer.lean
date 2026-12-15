import Review.formal.GroupRAMVisit

/-!
The answer consists of two natural registers. A zero second register
reports absence, while k+1 reports a logarithm k. Fold helpers expose
the index and current state in a uniformly enlarged environment.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction Parameters

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
    {n m : ι → ℕ} {x y : ι → Option ℕ} {a b : ι → Answer}

def optionNat : Option ℕ → ℕ
  | none => 0
  | some k => k+1

def answerData (a : Answer) : Data := .pair (.n a.order) (.n (optionNat a.log?))

abbrev OptionE (e : Env ι) (x : ι → Option ℕ) := NatE e (fun i => optionNat (x i))
abbrev AnswerE (e : Env ι) (a : ι → Answer) := Build e (fun i => answerData (a i))

theorem Build.steps (h : NatE e n) (t : Subexp e.s n) (x : ι → ℕ → Data)
    (z : Build e (fun i => x i 0))
    (room : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ k : κ → ℕ, (∀ j, k j < n (r j)) → Poly d.s (fun j => (x (r j) (k j)).size))
    (step : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r → ∀ k : κ → ℕ,
      NatE d k → (∀ j, k j < n (r j)) → Build d (fun j => x (r j) (k j)) →
      Build d (fun j => x (r j) (k j+1))) :
    Build e (fun i => x i (n i)) := by
  have q : ShortStates e n x := room (Over.pull e row) col col_lt
  exact Build.fold h t x z q (step (visit_over h q) col (visit_index h q) col_lt (visit_state h q))

theorem NatE.boundedFold (h : NatE e n) (t : Subexp e.s n) (x : ι → ℕ → ℕ)
    (z : NatE e (fun i => x i 0)) (p : Poly e.s (fun i => bits (m i)))
    (room : ∀ i k, k < n i → x i k ≤ m i)
    (step : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r → ∀ k : κ → ℕ,
      NatE d k → (∀ j, k j < n (r j)) → NatE d (fun j => x (r j) (k j)) →
      NatE d (fun j => x (r j) (k j+1))) :
    NatE e (fun i => x i (n i)) :=
  Build.steps h t (fun i k => .n (x i k)) z
    (fun w _k lt => ((w.poly p).add (Bound.lit _ 1)).down fun j =>
      Nat.succ_le_succ (bits_monotone (room _ _ (lt j)))) step

namespace OptionE

theorem absent (e : Env ι) : OptionE e (fun _ => none) := NatE.lit _ 0

theorem present (a : NatE e n) : OptionE e (fun i => some (n i)) :=
  a.add (NatE.lit _ 1)

theorem code (a : OptionE e x) : NatE e (fun i => optionNat (x i)) := a

theorem change (a : OptionE e x) (h : ∀ i, x i=y i) : OptionE e y := funext h ▸ a

theorem overMap (a : OptionE e x) (w : Over e d r) : OptionE d (fun j => x (r j)) := a.lift w

theorem get (a : OptionE e x) : NatE e (fun i => (x i).getD 0) :=
  (a.code.sub (NatE.lit _ 1)).congr fun i => by cases x i <;> simp [optionNat]

theorem isNone (a : OptionE e x) : BoolE e (fun i => decide (x i=none)) :=
  (a.code.eq (NatE.lit _ 0)).congr fun i => by cases x i <;> simp [optionNat]

theorem ite (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (a : OptionE e x) (b : OptionE e y) : OptionE e (fun i => if p i then x i else y i) :=
  (Build.ite p h a b).congr fun i => by by_cases v : p i <;> simp [v]

theorem fold (h : NatE e n) (t : Subexp e.s n) (u : ι → ℕ → Option ℕ)
    (z : OptionE e (fun i => u i 0)) (p : Poly e.s (fun i => bits (m i)))
    (room : ∀ i k, k < n i → ∀ v, u i k=some v → v < m i)
    (step : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r → ∀ k : κ → ℕ,
      NatE d k → (∀ j, k j < n (r j)) → OptionE d (fun j => u (r j) (k j)) →
      OptionE d (fun j => u (r j) (k j+1))) :
    OptionE e (fun i => u i (n i)) := by
  refine NatE.boundedFold h t (fun i k => optionNat (u i k)) z p ?_ step
  intro i k hk
  cases q : u i k with
  | none => exact Nat.zero_le _
  | some v => exact room i k hk v q

theorem some_get {v : Option ℕ} (h : v≠none) : v=some (v.getD 0) := by
  cases v
  · contradiction
  · rfl

theorem casesE (a : OptionE e x) {f : ι → Data}
    (noneCase : Build (e.pull (Subtype.val : {i // x i=none} → ι)) (fun i => f i.val))
    (someCase : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ k : κ → ℕ, NatE d k → (∀ j, x (r j)=some (k j)) → Build d (fun j => f (r j))) :
    Build e f := by
  apply Build.branch (fun i => x i=none) a.isNone noneCase
  let w := Over.restrict e (fun i => x i≠none)
  exact someCase w _ (a.get.lift w) fun j => some_get j.property

end OptionE

namespace AnswerE

theorem make (h : NatE e n) (g : OptionE e x) :
    AnswerE e (fun i => ⟨n i,x i⟩) := h.pair g

theorem order (h : AnswerE e a) : NatE e (fun i => (a i).order) := h.fst

theorem log (h : AnswerE e a) : OptionE e (fun i => (a i).log?) := h.snd

theorem overMap (h : AnswerE e a) (w : Over e d r) : AnswerE d (fun j => a (r j)) := h.lift w

theorem change (h : AnswerE e a) (u : ∀ i, a i=b i) : AnswerE e b := funext u ▸ h

theorem ite (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (x : AnswerE e a) (y : AnswerE e b) : AnswerE e (fun i => if p i then a i else b i) :=
  (Build.ite p h x y).congr fun i => by by_cases v : p i <;> simp [v]

end AnswerE
end ECDLP.RAM

