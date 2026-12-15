import Review.formal.NumericalCoreCost
import Review.formal.GaussGrowthSearch

/-!
# Uniform fees over all legal inputs and internal parameters

A fee has four coordinates. The first may take subexponential values.
The remaining coordinates must have polynomial growth in the field
bit length. Finite suprema are specifications of uniform bounds. The
program never computes these suprema.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Growth ECDLP.Poisson
open Scalar
variable {ι κ : Type*} {s : Scale ι} {d n t k u a b e r j : ι → ℕ}
variable {q : ι → Fee}

structure Affordable (s : Scale ι) (q : ι → Fee) : Prop where
  time : Subexp s (fun i => (q i).time)
  space : Poly s (fun i => (q i).space)
  word : Poly s (fun i => (q i).word)
  output : Poly s (fun i => (q i).output)

def Fee.upper (n : ℕ) (f : ℕ → Fee) : Fee where
  time := (Finset.range (n+1)).sup fun j => (f j).time
  space := (Finset.range (n+1)).sup fun j => (f j).space
  word := (Finset.range (n+1)).sup fun j => (f j).word
  output := (Finset.range (n+1)).sup fun j => (f j).output

theorem Bills.upper {f : ℕ → Fee} {n j : ℕ} {p : Run ℚ} {y : ℚ}
    (h : Bills p y (f j)) (l : j ≤ n) : Bills p y (Fee.upper n f) := by
  have m : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le l)
  exact Quoted.up h (Finset.le_sup (f:=fun k => (f k).time) m)
    (Finset.le_sup (f:=fun k => (f k).space) m) (Finset.le_sup (f:=fun k => (f k).word) m)
    (Finset.le_sup (f:=fun k => (f k).output) m)

def restrict (s : Scale ι) (f : κ → ι) : Scale κ :=
  s.reindex f

theorem pull (h : Poly s a) (f : κ → ι) : Poly (restrict s f) (fun i => a (f i)) := by
  obtain ⟨k,p⟩ := h
  exact ⟨k,fun i => p (f i)⟩

theorem pull_dim (h : SmallDim s a) (f : κ → ι) : SmallDim (restrict s f) (fun i => a (f i)) := by
  obtain ⟨k,p⟩ := h
  exact ⟨k,fun i => p (f i)⟩

abbrev Child (n : ι → ℕ) := Σ i, Fin (n i+1)

def subscale (s : Scale ι) (n : ι → ℕ) := restrict s (fun x : Child n => x.1)

theorem pick_poly (p : Poly s n) : Poly (subscale s n) (fun x : Child n => x.2.val) :=
  (pull p (fun x : Child n => x.1)).down (fun x => Nat.le_of_lt_succ x.2.isLt)

theorem pick_dim (p : SmallDim s n) : SmallDim (subscale s n) (fun x : Child n => x.2.val) :=
  (pull_dim p (fun x : Child n => x.1)).down (fun x => Nat.le_of_lt_succ x.2.isLt)

theorem sup_bound {v : ι → ℕ} {g : ι → ℕ → ℕ} (k : ℕ)
    (h : ∀ x : Child n, g x.1 x.2.val ≤ v x.1 ^ k) (i : ι) :
    (Finset.range (n i+1)).sup (g i) ≤ v i ^ k := by
  apply Finset.sup_le
  intro j l
  exact h ⟨i,⟨j,Finset.mem_range.mp l⟩⟩

theorem upper_growth {f : ι → ℕ → Fee}
    (h : Affordable (subscale s n) (fun x : Child n => f x.1 x.2.val)) :
    Affordable s (fun i => Fee.upper (n i) (f i)) := by
  obtain ⟨t,pt⟩ := h.time
  obtain ⟨a,pa⟩ := h.space
  obtain ⟨b,pb⟩ := h.word
  obtain ⟨e,pe⟩ := h.output
  exact ⟨⟨t,sup_bound (g:=fun i j => (f i j).time) (v:=s.exp.size) t pt⟩,
    ⟨a,sup_bound (g:=fun i j => (f i j).space) (v:=s.poly.size) a pa⟩,
    ⟨b,sup_bound (g:=fun i j => (f i j).word) (v:=s.poly.size) b pb⟩,
    ⟨e,sup_bound (g:=fun i j => (f i j).output) (v:=s.poly.size) e pe⟩⟩

theorem Affordable.before (h : Affordable s q) (pt : Subexp s t) (pr : Poly s r)
    (pa : Poly s a) (pk : Poly s k) :
    Affordable s (fun i => (q i).before (t i) (r i) (a i) (k i)) :=
  ⟨pt.add h.time,pr.max (pk.add h.space),pa.max h.word,h.output⟩

theorem Affordable.scalar (h : Affordable s q) (pt : Poly s t) (pa : Poly s a) (pk : Poly s k) :
    Affordable s (fun i => beforeScalar (q i) (t i) (a i) (k i)) :=
  h.before pt.time ((Bound.lit s.poly 5).mul pt)
    (((Bound.lit s.poly 2).mul pa).add (Bound.lit s.poly 1)) pk

theorem Affordable.control (h : Affordable s q) (pt : Subexp s t) (pr : Poly s r)
    (pa : Poly s a) :
    Affordable s (fun i => (q i).control (t i) (r i) (a i)) :=
  ⟨pt.add h.time,pr.add h.space,pa.max h.word,h.output⟩

local macro "polyfee" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

theorem Affordable.stream (h : Affordable s q) (pd : SmallDim s d) (pm : Poly s n)
    (pk : Poly s k) : Affordable s (fun i => (q i).stream (d i) (n i) (k i)) := by
  obtain ⟨t,r,w,o⟩ := h
  have d₀ := pd.poly
  have u := Poly.raise (pm.add (Bound.lit _ 1)) pd
  have a := pk.time
  constructor
  · simp only [Fee.stream,streamTime,elapsed]
    polyfee
  · simp only [Fee.stream,streamSpace]
    polyfee
  · simp only [Fee.stream,streamWord,streamSize]
    polyfee
  · simp only [Fee.stream,streamSize]
    polyfee

end ECDLP.Numerics.Cost
