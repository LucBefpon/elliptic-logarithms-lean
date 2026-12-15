import Review.formal.TateSuffixLeaf
import Review.formal.TateRAMWord

/-!
# Polynomial-size representations of the four clearing residues

Two numerator/denominator pairs are maintained. Every use of a formal
inverse swaps registers and therefore remains defined at all samples.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}
open ECDLP.Tate.Schedule.Lazy ECDLP.Tate.Suffix
variable {X Y : ∀ i, (p i).K × (p i).K}
    {u v t : ∀ i, Four (p i).K} {E : ∀ i, Clear.Key (I i) → (p i).K}

structure PairE (e : Env ι) {p : ι → Prime} (x : ∀ i, (p i).K × (p i).K) : Prop where
  fst : Elem e (fun i => (x i).1)
  snd : Elem e (fun i => (x i).2)

structure FourE (e : Env ι) {p : ι → Prime} (u : ∀ i, Four (p i).K) : Prop where
  x : PairE e (fun i => (u i).1)
  y : PairE e (fun i => (u i).2)

namespace PairE
theorem lift (h : PairE e X) (w : Over e f r) : PairE f (fun i => X (r i)) :=
  ⟨h.fst.lift w,h.snd.lift w⟩
theorem atom {s : ∀ i, (p i).K} (t : Elem e s) :
    PairE e (fun i => (s i,((1:ℕ):(p i).K))) := ⟨t,t.toPrimeE.lit 1⟩
theorem lit (h : PrimeE e p) (k : ℕ) :
    PairE e (fun i => ((k : (p i).K),((1:ℕ):(p i).K))) := atom (h.lit k)
theorem swap (h : PairE e X) : PairE e (fun i => (X i).swap) := ⟨h.snd,h.fst⟩
theorem neg (h : PairE e X) : PairE e (fun i => (-(X i).1,(X i).2)) := ⟨h.fst.neg,h.snd⟩
theorem add (h : PairE e X) (k : PairE e Y) :
    PairE e (fun i => ((X i).1*(Y i).2+(Y i).1*(X i).2,(X i).2*(Y i).2)) :=
  ⟨(h.fst.mul k.snd).add (k.fst.mul h.snd),h.snd.mul k.snd⟩
theorem mul (h : PairE e X) (k : PairE e Y) :
    PairE e (fun i => ((X i).1*(Y i).1,(X i).2*(Y i).2)) :=
  ⟨h.fst.mul k.fst,h.snd.mul k.snd⟩
theorem sub (h : PairE e X) (k : PairE e Y) :
    PairE e (fun i => ((X i).1*(Y i).2+(-(Y i).1)*(X i).2,(X i).2*(Y i).2)) :=
  h.add k.neg
theorem sq (h : PairE e X) : PairE e (fun i => ((X i).1*(X i).1,(X i).2*(X i).2)) := h.mul h
end PairE

def encodeFour {p : Prime} (x : Four p.K) : Data :=
  .pair (.pair (.n x.1.1.val) (.n x.1.2.val)) (.pair (.n x.2.1.val) (.n x.2.2.val))

namespace FourE
theorem lift (h : FourE e u) (w : Over e f r) : FourE f (fun i => u (r i)) :=
  ⟨h.x.lift w,h.y.lift w⟩
theorem congr (h : FourE e u) (eq : ∀ i, u i=v i) : FourE e v := funext eq ▸ h
theorem encode (h : FourE e u) : Build e (fun i => encodeFour (u i)) :=
  (h.x.fst.val.pair h.x.snd.val).pair (h.y.fst.val.pair h.y.snd.val)
theorem decode (m : PrimeE e p) (h : Build e (fun i => encodeFour (u i))) : FourE e u :=
  ⟨⟨⟨m,h.fst.fst⟩,⟨m,h.fst.snd⟩⟩,⟨⟨m,h.snd.fst⟩,⟨m,h.snd.snd⟩⟩⟩
theorem ite (c : ι → Prop) [DecidablePred c] (v' : BoolE e (fun i => decide (c i)))
    (h : FourE e u) (k : FourE e v) :
    FourE e (fun i => if c i then u i else v i) :=
  decode h.x.fst.toPrimeE ((Build.ite c v' h.encode k.encode).congr
    (fun i => by split <;> rfl))
theorem branch (d : PrimeE e p) (c : ι → Prop) [DecidablePred c]
    (w : BoolE e (fun i => decide (c i)))
    (h : FourE (e.pull (Subtype.val : {i // c i} → ι)) (fun i => u i.val))
    (k : FourE (e.pull (Subtype.val : {i // ¬c i} → ι)) (fun i => u i.val)) :
    FourE e u := decode d (Build.branch c w h.encode k.encode)

theorem det (h : FourE e u) (k : FourE e v) :
    PairE e (fun i => ((toPair (u i)).det (toPair (v i)))) :=
  (h.x.mul k.y).sub (h.y.mul k.x)

theorem combine {s b c d : ∀ i, Four (p i).K}
    (h : FourE e u) (k : FourE e v) (l : FourE e t)
    (m : FourE e s) (o : FourE e b) (r : FourE e c) (w : FourE e d) :
    FourE e (fun i => Lazy.combine (u i) (v i) (t i) (s i) (b i) (c i) (d i)) :=
  let x := ((m.det l).mul (o.det k)).mul (h.det w).swap
  let j := ((m.det r).mul o.x).mul (h.det l).swap
  ⟨x,((x.mul k.y).sub j).mul k.x.swap⟩
end FourE
end ECDLP.Tate.Uniform
