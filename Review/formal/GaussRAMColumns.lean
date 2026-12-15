import Review.formal.GaussRAMBezout

/-!
# Uniform arithmetic on columns and the elementary completion update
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

open DLog.RationalLLL (sweep firstViolation potential coefficients corrections readTable read_store
  iterate fuel denominator)
open DLog.FastMatrix (tabulate tabulate_eq)
open DLog.Kannan (project)
variable {δ : ι → ℚ}


variable {T : ∀ i, ZMat (n i)} {z y : ∀ i, Fin (n i) → ℤ}
    {p q r t : ι → ℤ}

theorem IntE.envelope {x : κ → ℤ} (h : Over e f ρ) (v : IntE f x) :
    ∃ b : ι → ℕ, Poly e.s b ∧ ∀ j, |x j| ≤ ((2^(b (ρ j)):ℕ):ℤ) := by
  have u := v.natAbs.width
  rw [h.scale] at u
  obtain ⟨b,p,q⟩ := RAM.envelope u
  refine ⟨b,p,fun j => ?_⟩
  rw [← Int.natCast_natAbs,Int.ofNat_le]
  exact two_budget (q j)

theorem ZVecE.envelope (v : ZVecE e z) (h : NatE e n) :
    ∃ b : ι → ℕ, Poly e.s b ∧ ∀ i j, |z i j| ≤ ((2^(b i):ℕ):ℤ) := by
  have t := tab_over h
  have x : IntE (tab h) (fun i => z i.1 i.2) := (v.lift t).get (fun i => i.2) (tab_index h)
  obtain ⟨b,p,q⟩ := IntE.envelope t x
  exact ⟨b,p,fun i j => q ⟨i,j⟩⟩

theorem ZMatE.envelope {T : ∀ i, Columns (n i) (m i)} (v : ZMatE e T)
    (h : NatE e n) (k : NatE e m) : ∃ b : ι → ℕ, Poly e.s b ∧ ∀ i, ZLimit (T i) (2^(b i)) := by
  have t := tab_over h
  have l := tab_over (k.lift t)
  have x : IntE (tab (k.lift t)) (fun i => T i.1.1 i.1.2 i.2) :=
    (v.lift (t.trans l)).get (fun i => i.1.2) (fun i => i.2) ((tab_index h).lift l)
      (tab_index (k.lift t))
  obtain ⟨b,p,q⟩ := IntE.envelope (t.trans l) x
  exact ⟨b,p,fun i j k => q ⟨⟨i,j⟩,k⟩⟩

theorem ZVecE.addVectors (v : ZVecE e z) (w : ZVecE e y) (h : NatE e n) (p : Poly e.s n) :
    ZVecE e (fun i => z i+y i) := by
  apply VecE.generate h p
  intro κ f ρ t j l
  exact IntE.add ((v.lift t).get j l) ((w.lift t).get j l)

theorem ZVecE.smul (v : ZVecE e z) (w : IntE e r) (h : NatE e n) (p : Poly e.s n) :
    ZVecE e (fun i => r i • z i) := by
  apply VecE.generate h p
  intro κ f ρ t j l
  exact IntE.mul (w.lift t) ((v.lift t).get j l)

theorem ZMatE.updateCol (v : ZMatE e T) (w : ZVecE e z) (h : NatE e n) (p : Poly e.s n)
    (j : ∀ i, Fin (n i)) (l : NatE e (fun i => (j i).val)) :
    ZMatE e (fun i => (T i).updateCol (j i) (z i)) := by
  apply MatE.generate h h p p
  intro κ f ρ t r c a b
  apply IntE.congr (IntE.ite _ (b.eq (l.lift t)) ((w.lift t).get r a)
    ((v.lift t).get r c a b))
  intro i
  by_cases q : c i = j (ρ i)
  · rw [q,ite_eq_left rfl,Matrix.updateCol_self]
  · rw [ite_eq_right (mt Fin.ext q),Matrix.updateCol_ne q]

theorem ZMatE.mix (v : ZMatE e T) (h : NatE e n) (a : Poly e.s n)
    (i j : ∀ k, Fin (n k)) (l : NatE e (fun k => (i k).val)) (m : NatE e (fun k => (j k).val))
    (b : IntE e p) (c : IntE e q) (d : IntE e r) (f : IntE e t) :
    ZMatE e (fun k => Completion.mix (T k) (i k) (j k) (p k) (q k) (r k) (t k)) := by
  have x := v.colAt h a i l
  have y := v.colAt h a j m
  have u := ZVecE.addVectors (ZVecE.smul x b h a) (ZVecE.smul y c h a) h a
  have w := ZVecE.addVectors (ZVecE.smul x d h a) (ZVecE.smul y f h a) h a
  exact (v.updateCol u h a i l).updateCol w h a j m

def completionData {n : ℕ} (s : ℤ × ZMat n) := Data.pair (encI s.1) (matrixData encI s.2)
abbrev CompletionE (e : Env ι) {n : ι → ℕ} (s : ∀ i, ℤ × ZMat (n i)) :=
  Build e (fun i => completionData (s i))

variable {S : ∀ i, ℤ × ZMat (n i)}

theorem CompletionE.step (v : CompletionE e S) (w : ZVecE e z) (h : NatE e n) (a : Poly e.s n)
    (i j : ∀ k, Fin (n k)) (l : NatE e (fun k => (i k).val)) (m : NatE e (fun k => (j k).val)) :
    CompletionE e (fun k => Completion.step (z k) (i k) (S k) (j k)) := by
  have x : IntE e (fun k => (S k).1) := v.fst
  have y : IntE e (fun k => z k (j k)) := w.get j m
  have g := IntE.natCast (x.gcd y)
  have u := x.extended y
  have b := ZMatE.mix (T:=fun k => (S k).2) v.snd h a i j l m (x.div g) (y.div g) u.2.neg u.1
  let P := fun k => j k = i k ∨ z k (j k) = 0
  have q : BoolE e (fun k => decide (P k)) :=
    ((m.eq l).or (y.eq (IntE.lit _ 0))).congr (fun k => by
      simp [P,Fin.ext_iff])
  apply (Build.ite P q v (g.pair b)).congr
  intro k
  simp only [Completion.step,tabulate_eq,P]
  split <;> rfl

theorem CompletionE.finish (v : CompletionE e S) (h : NatE e n) (a : Poly e.s n)
    (i : ∀ k, Fin (n k)) (l : NatE e (fun k => (i k).val)) :
    ZMatE e (fun k => Completion.finish (S k) (i k)) := by
  have x : IntE e (fun k => (S k).1) := v.fst
  have M : ZMatE e (fun k => (S k).2) := v.snd
  have y := ZVecE.smul (M.colAt h a i l) (IntE.lit e (-1)) h a
  apply (Build.ite _ (x.lt (IntE.lit e 0)) (M.updateCol y h a i l) M).congr
  intro k
  simp only [Completion.finish,tabulate_eq]
  split <;> rfl

end ECDLP.RAM
