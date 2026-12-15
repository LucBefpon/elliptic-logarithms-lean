import Review.formal.GroupRAMResidual

/-! Primality by trial division and removal of complete powers. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction Parameters

variable {ι : Type} {e : Env ι} {n l t : ι → ℕ}

theorem BoolE.andTest {a b : ι → Prop} [DecidablePred a] [DecidablePred b]
    (h : BoolE e (fun i => decide (a i))) (g : BoolE e (fun i => decide (b i))) :
    BoolE e (fun i => decide (a i ∧ b i)) :=
  (h.and g).congr fun _ => (Bool.decide_and ..).symm

theorem BoolE.notTest {a : ι → Prop} [DecidablePred a] (h : BoolE e (fun i => decide (a i))) :
    BoolE e (fun i => decide (¬a i)) :=
  h.not.congr fun _ => (decide_not ..).symm

theorem NatE.prime (a : NatE e n) (p : Subexp e.s n) :
    BoolE e (fun i => decide (n i).Prime) := by
  let q := fun i (j : Fin (n i)) => ¬(2 ≤ j.val ∧ j.val ∣ n i)
  have test : BoolE e (fun i => decide (∀ j, q i j)) := by
    apply BoolE.allFin a p
    intro κ d r w j hj
    exact (((NatE.lit d 2).le hj).andTest (hj.divides (a.lift w))).notTest
  refine (((NatE.lit e 2).le a).andTest test).congr ?_
  intro i
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Nat.prime_def_lt']
  exact and_congr_right fun _ => ⟨fun h m u v dv => h ⟨m,v⟩ ⟨u,dv⟩,
    fun h j dv => h j.val dv.1 j.isLt dv.2⟩

theorem NatE.divisor (a : NatE e n) (b : NatE e t) (p : Subexp e.s t) :
    OptionE e (fun i => smallDivisor (n i) (t i)) := by
  let f := fun i j => if (j+1).Prime ∧ j+1 ∣ n i then some (j+1) else none
  refine (OptionE.scan true b p f ?_).change ?_
  · intro κ d r w k hk lt
    have q := hk.add (NatE.lit d 1)
    have prime := q.prime ((w.subexp p).down fun i => lt i)
    exact OptionE.ite _ (prime.andTest (q.divides (a.lift w)))
      (OptionE.present q) (OptionE.absent d)
  · intro i
    induction t i with
    | zero => rfl
    | succ k ih =>
      rw [Search.scan,ih,smallDivisor]
      by_cases h : (k+1).Prime ∧ k+1 ∣ n i <;> simp [f,h,Signed.prefer]

namespace Strip

def push (l : ℕ) (p : ℕ × ℕ) :=
  if l ∣ p.2 then (p.1+1,p.2/l) else p

theorem update (l t n : ℕ) :
    push l (strip l t n) = strip l (t+1) n := by
  induction t generalizing n with
  | zero =>
    rw [strip,strip]
    unfold push
    split <;> rfl
  | succ t ih =>
    by_cases dv : l ∣ n
    · conv_rhs => rw [strip,ite_eq_left dv]
      dsimp only
      conv_rhs => rw [← ih (n/l)]
      conv_lhs => rw [strip,ite_eq_left dv]
      dsimp only
      unfold push
      split <;> rfl
    · simp only [strip,ite_eq_right dv,push]

theorem bounds (l t n : ℕ) :
    (strip l t n).1 ≤ t ∧ (strip l t n).2 ≤ n := by
  induction t with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ t ih =>
    rw [← update,push]
    split
    · exact ⟨Nat.succ_le_succ ih.1,(Nat.div_le_self ..).trans ih.2⟩
    · exact ⟨ih.1.trans (Nat.le_succ _),ih.2⟩

def data (p : ℕ × ℕ) : Data := .pair (.n p.1) (.n p.2)

theorem run (a : NatE e l) (b : NatE e t) (p : Subexp e.s t) (c : NatE e n) :
    Build e (fun i => data (strip (l i) (t i) (n i))) := by
  let x := fun i k => data (strip (l i) k (n i))
  refine Build.steps b p x ((NatE.lit _ 0).pair c) ?_ ?_
  · intro κ d r w k lt
    have low (j : κ) := bounds (l (r j)) (k j) (n (r j))
    have f : Poly d.s (fun j => (Data.n (strip (l (r j)) (k j) (n (r j))).1).size) :=
      (w.poly b.size).down fun j => Nat.succ_le_succ
        (bits_monotone ((low j).1.trans (lt j).le))
    have g : Poly d.s (fun j => (Data.n (strip (l (r j)) (k j) (n (r j))).2).size) :=
      (w.poly c.size).down fun j => Nat.succ_le_succ (bits_monotone (low j).2)
    exact polyPair f g
  · intro κ d r w k _ _ old
    let z := fun j => strip (l (r j)) (k j) (n (r j))
    have f : NatE d (fun j => (z j).1) := old.fst
    have g : NatE d (fun j => (z j).2) := old.snd
    have hit := NatE.divides (a.lift w) g
    have new := (f.add (NatE.lit _ 1)).pair (g.div (a.lift w))
    refine (Build.ite _ hit new old).congr ?_
    intro j
    dsimp only [x,z]
    rw [← update,push]
    split <;> rfl

end Strip

theorem NatE.strip (a : NatE e l) (b : NatE e t) (p : Subexp e.s t) (c : NatE e n) :
    NatE e (fun i => (GroupReduction.strip (l i) (t i) (n i)).1) ∧
    NatE e (fun i => (GroupReduction.strip (l i) (t i) (n i)).2) :=
  ⟨(Strip.run a b p c).fst,(Strip.run a b p c).snd⟩

end ECDLP.RAM

