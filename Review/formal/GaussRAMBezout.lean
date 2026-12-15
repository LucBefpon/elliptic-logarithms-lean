import Review.formal.GaussRAMLLL
import Review.formal.GaussDivisions

/-!
# Uniform signed extended Euclid

The loop runs for twice the larger input bit length plus two.
At a zero first remainder it freezes both coefficient rows.
-/
namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}

open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.RationalGeometry (QMat QV)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
variable {G : ∀ i, QMat (n i)} {s : Scale ι}
variable {b h N a u : ι → ℕ}

local macro "psize" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

namespace Bezout
open Euclid

structure Registers where
  a : ℕ
  b : ℕ
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ

def seed (a b : ℕ) : Registers := ⟨a,b,1,0,0,1⟩

def step (r : Registers) : Registers :=
  if r.a = 0 then r else
  let d := ((r.b/r.a:ℕ):ℤ)
  ⟨r.b%r.a,r.a,r.u-d*r.x,r.v-d*r.y,r.x,r.y⟩

def out (r : Registers) := (r.b,r.u,r.v)

def code (r : Registers) :=
  Data.pair (.pair (.n r.a) (.n r.b))
    (.pair (.pair (encI r.x) (encI r.y)) (.pair (encI r.u) (encI r.v)))

def fieldSize (k : ℕ) := 2*(k+2) + 4*signedSize k + 5

theorem complete (r : Registers) (k : ℕ) (h : steps r.a r.b ≤ k) :
    out (step^[k] r) = Nat.xgcdAux r.a r.x r.y r.b r.u r.v := by
  induction k generalizing r with
  | zero =>
    rw [steps] at h
    split at h
    · rename_i q
      rw [q,Nat.xgcd_zero_left]
      rfl
    · omega
  | succ k ih =>
    by_cases d : r.a = 0
    · have fixed : step r = r := by rw [step,ite_eq_left d]
      rw [Function.iterate_fixed fixed,d,Nat.xgcd_zero_left]
      rfl
    rw [steps,dite_eq_right d] at h
    rw [Function.iterate_succ_apply,ih,Nat.xgcdAux_rec (Nat.pos_of_ne_zero d)]
    · simp only [step,ite_eq_right d,Int.natCast_ediv]
    · simp only [step,ite_eq_right d]
      omega

theorem sized {r : Registers} {k : ℕ} (a : Safe r.a r.b r.x r.u (2^k))
    (b : Safe r.a r.b r.y r.v (2^k)) (l : ℕ) : (code (step^[l] r)).size ≤ fieldSize k := by
  induction l generalizing r with
  | zero =>
    have ha := bits_upper a.r
    have hb := bits_upper a.prev
    have x := encI_fits a.coeff
    have y := encI_fits b.coeff
    have u := encI_fits a.old
    have v := encI_fits b.old
    simp only [Function.iterate_zero_apply,code,Data.size_pair,Data.size_n,fieldSize]
    omega
  | succ l ih =>
    rw [Function.iterate_succ_apply,step]
    split
    · exact ih a b
    · rename_i d
      exact ih (a.step d) (b.step d)

theorem stepE {r : ι → Registers} (v : Build e (fun i => code (r i))) :
    Build e (fun i => code (step (r i))) := by
  have a : NatE e (fun i => (r i).a) := v.fst.fst
  have b : NatE e (fun i => (r i).b) := v.fst.snd
  have x : IntE e (fun i => (r i).x) := v.snd.fst.fst
  have y : IntE e (fun i => (r i).y) := v.snd.fst.snd
  have u : IntE e (fun i => (r i).u) := v.snd.snd.fst
  have w : IntE e (fun i => (r i).v) := v.snd.snd.snd
  have d := IntE.natCast (b.div a)
  have z := ((b.mod a).pair a).pair (((u.sub (d.mul x)).pair (w.sub (d.mul y))).pair v.snd.fst)
  apply (Build.ite _ (a.eq (NatE.lit e 0)) v z).congr
  intro i
  rw [step]
  split <;> rfl

def resultData (t : ℕ × ℤ × ℤ) :=
  Data.pair (.n t.1) (.pair (encI t.2.1) (encI t.2.2))

theorem run {x y : ι → ℕ} (v : NatE e x) (w : NatE e y) :
    Build e (fun i => resultData (Nat.xgcdAux (x i) 1 0 (y i) 0 1)) := by
  let k := fun i => max (ECDLP.Parameters.bits (x i)) (ECDLP.Parameters.bits (y i))
  have u : Poly e.s k := v.width.max w.width
  have t : NatE e k := v.bitLength.max w.bitLength
  let l := fun i => 2*k i+2
  have p : Poly e.s l := ((Bound.lit _ 2).mul u).add (Bound.lit _ 2)
  have h : NatE e l := ((NatE.lit _ 2).mul t).add (NatE.lit _ 2)
  have f (i : ι) : Fits (x i) (k i) := two_budget (le_max_left _ _)
  have g (i : ι) : Fits (y i) (k i) := two_budget (le_max_right _ _)
  let r := fun i => seed (x i) (y i)
  let z := fun i j => code (step^[j] (r i))
  have c : Poly e.s (fun i => fieldSize (k i)) := by
    have := poly_signedSize u
    unfold fieldSize
    psize
  have q : ShortStates e l z :=
    (poly_pull c row).down (fun j => sized (r:=r j.1)
      (registers (f j.1) (g j.1) (.inl .start)) (registers (f j.1) (g j.1) (.inr .start)) _)
  have a := IntE.lit e 0
  have b := IntE.lit e 1
  have init : Build e (fun i => z i 0) := (v.pair w).pair ((b.pair a).pair (a.pair b))
  have d : Build (current q) (fun j => z (row j) (col j+1)) :=
    (stepE (r:=fun j => step^[col j] (r (row j))) (current_state q)).congr
      (fun _ => by simp only [z,Function.iterate_succ_apply'])
  have o := Build.loop h p.time z init q d
  have m : Build e (fun i => resultData (out (step^[l i] (r i)))) := o.fst.snd.pair o.snd.snd
  exact m.congr fun i => congrArg resultData (complete (r i) (l i) (steps_le (f i) (y i)))

end Bezout

theorem IntE.gcd {x y : ι → ℤ} (v : IntE e x) (w : IntE e y) :
    NatE e (fun i => Int.gcd (x i) (y i)) :=
  v.natAbs.gcd w.natAbs

theorem IntE.extended {x y : ι → ℤ} (v : IntE e x) (w : IntE e y) :
    IntE e (fun i => Int.gcdA (x i) (y i)) ∧ IntE e (fun i => Int.gcdB (x i) (y i)) := by
  have z := Bezout.run v.natAbs w.natAbs
  simp only [Nat.xgcdAux_val,Nat.xgcd_val] at z
  have a : IntE e (fun i => Nat.gcdA (x i).natAbs (y i).natAbs) := z.snd.fst
  have b : IntE e (fun i => Nat.gcdB (x i).natAbs (y i).natAbs) := z.snd.snd
  constructor
  · apply (IntE.ite _ (v.lt (IntE.lit e 0)) a.neg a).congr
    intro i
    cases x i <;> cases y i <;> simp [Int.gcdA]
  · apply (IntE.ite _ (w.lt (IntE.lit e 0)) b.neg b).congr
    intro i
    cases x i <;> cases y i <;> simp [Int.gcdB]

end ECDLP.RAM
