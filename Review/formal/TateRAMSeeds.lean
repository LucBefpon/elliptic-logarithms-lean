import Review.formal.TateRAMFour
import Review.formal.TateRAMMatrix

/-! # Uniform scalar input and leaf formulas for a suffix row -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}
open ECDLP.Tate.Schedule.Lazy ECDLP.Tate.Suffix
variable {X Y : ∀ i, (p i).K × (p i).K}
    {u v t : ∀ i, Four (p i).K} {E : ∀ i, Clear.Key (I i) → (p i).K}

structure Seeds (e : Env ι) {p : ι → Prime} {I : ι → Type}
    (a : ∀ i, Axes (I i)) (E : ∀ i, Clear.Key (I i) → (p i).K) : Prop extends PrimeE e p where
  axis : AxisE e a
  w₁ : Elem e (fun i => E i .a₁)
  w₂ : Elem e (fun i => E i .a₂)
  w₃ : Elem e (fun i => E i .a₃)
  w₄ : Elem e (fun i => E i .a₄)
  w₆ : Elem e (fun i => E i .a₆)
  readX : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
      Elem f (fun v => E (r v) (.X (j v)))
  readY : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
      Elem f (fun v => E (r v) (.Y (j v)))
  readC : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
      Elem f (fun v => E (r v) (.c (j v)))
  readCP : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
    ∀ k : ∀ v, I (r v), IndexE f (fun v => a (r v)) k →
      Elem f (fun v => E (r v) (.cp (j v) (k v)))

namespace Seeds
variable (h : Seeds e a E)
include h

theorem lift (w : Over e f r) : Seeds f (fun j => a (r j)) (fun j => E (r j)) :=
  ⟨h.toPrimeE.lift w,h.axis.lift w,h.w₁.lift w,h.w₂.lift w,h.w₃.lift w,h.w₄.lift w,h.w₆.lift w,
    fun z => h.readX (w.trans z),fun z => h.readY (w.trans z),
    fun z => h.readC (w.trans z),fun z => h.readCP (w.trans z)⟩

variable [∀ i, DecidableEq (I i)]

theorem empty : FourE e (fun i => Suffix.empty (E i)) := by
  simp only [Suffix.empty_formula]
  exact ⟨PairE.lit h.toPrimeE 0, PairE.lit h.toPrimeE 1⟩

theorem basic (x' : IndexE e a x) : FourE e (fun i => Suffix.basic (E i) (x i)) :=
  let c := PairE.atom (h.readC (Over.refl _) _ x')
  ⟨c,c.mul (PairE.atom (h.readX (Over.refl _) _ x'))⟩

theorem single (x' : IndexE e a x) (z : ι → ℤ) :
    FourE e (fun i => Suffix.single (E i) (x i) (z i)) :=
  (h.basic x').congr (fun _ => (Suffix.single_formula ..).symm)

theorem direct (x' : IndexE e a x) (y' : IndexE e a y) (ne : ∀ i, x i≠y i) :
    FourE e (fun i => Suffix.direct (E i) (x i) (y i) (ne i)) :=
  let w := Over.refl e
  let x₁ := PairE.atom (h.readX w _ x')
  let x₂ := PairE.atom (h.readX w _ y')
  let y₁ := PairE.atom (h.readY w _ x')
  let y₂ := PairE.atom (h.readY w _ y')
  let u := x₁.sub x₂
  let v := y₁.sub y₂
  let l := v.sq.add (((PairE.atom h.w₁).mul v).mul u)
  let r := (((PairE.atom h.w₂).add x₁).add x₂).mul u.sq
  let c := PairE.atom (h.readCP w _ x' _ y')
  ⟨c,(c.mul (l.sub r)).mul u.sq.swap⟩

theorem plus (x : FourE e u) (y : FourE e v) (z : FourE e t) :
    FourE e (fun i => Lazy.plus (E i) (u i) (v i) (t i)) :=
  let b := PairE.lit h.toPrimeE 2
  let f := PairE.lit h.toPrimeE 4
  let g := ((PairE.atom h.w₁).sq.add (f.mul (PairE.atom h.w₂))).neg
  let m := ((b.mul (PairE.atom h.w₄)).add ((PairE.atom h.w₁).mul (PairE.atom h.w₃))).neg
  let n := ((PairE.atom h.w₃).sq.add (f.mul (PairE.atom h.w₆))).neg
  let r := ((b.mul x.y).mul y.y).mul ((x.y.mul y.x).add (y.y.mul x.x))
  let l := (((g.mul x.y).mul y.y).mul x.x).mul y.x
  let p := m.mul (((x.y.mul x.x).mul y.x.sq).add ((y.y.mul y.x).mul x.x.sq))
  let q := (n.mul x.x.sq).mul y.x.sq
  let d := ((r.sub l).sub p).sub q
  let a := (x.det y).sq.mul z.x.swap
  ⟨a,(d.sub (a.mul z.y)).mul z.x.swap⟩

theorem mixed (x' : IndexE e a x) (y' : IndexE e a y) (ne : ∀ i, x i≠y i) :
    FourE e (fun i => Suffix.mixed (E i) (x i) (y i) (ne i)) :=
  h.plus (h.basic x') (h.basic y') (h.direct x' y' ne)

theorem pair {s t : ι → ℤ} (x' : IndexE e a x) (y' : IndexE e a y)
    (ne : ∀ i, x i≠y i) (r : IntE e s) (p : IntE e t) :
    FourE e (fun i => Suffix.pair (E i) (x i) (y i) (ne i) (s i) (t i)) := by
  let k := IntE.lit e 1
  let b := h.direct x' y' ne
  exact (FourE.ite _ (r.eq k)
    (FourE.ite _ (p.eq k) b (h.mixed x' y' ne))
    (FourE.ite _ (p.eq k) (h.mixed y' x' (fun i => (ne i).symm)) b)).congr
      (fun _ => (Suffix.pair_formula ..).symm)
end Seeds
end ECDLP.Tate.Uniform
