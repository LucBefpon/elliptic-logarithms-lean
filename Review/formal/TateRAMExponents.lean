import Review.formal.TateRAMWord

/-!
# The rectangular Laurent words as first-order integer instructions

These identities hold at all integer probes. The signs of the exponents
are left intact even outside the box used in the coefficient identity.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}
open ECDLP.Laurent
variable {u v t : ∀ i, I i → ℤ} {z s k : ι → ℤ} {j : ∀ i, Key (I i)}
    {l : ι → Slots} {w w' : ∀ i, Laurent.Word (I i)}

structure SlotsE (e : Env ι) (l : ι → Slots) : Prop where
  read : ∀ j : Fin 4, IntE e (fun i => l i j)

theorem SlotsE.lift (h : SlotsE e l) (w : Over e f r) :
    SlotsE f (fun i => l (r i)) := ⟨fun j => (h.read j).over w⟩

namespace WordE
theorem odd (m : AxisE e a) (h : Signal e a u) (r : NatE e n)
    (i : IntE e z) (j : IntE e s) (b : IntE e k) :
    WordE e a (fun l => Laurent.odd (u l) (n l) (z l) (s l) (k l)) :=
  let t := r.mul r
  let p := (NatE.lit e 2).mul r
  let d := (NatE.lit e 4).mul ((t.add t).add p)
  let v := (IntE.lit e 2).mul ((IntE.lit e 1).sub (IntE.natCast (p.add (NatE.lit e 1))))
  let f := (IntE.lit e 4).mul b
  let x := form m i j (u:=fun l t => u l t * (4 * k l)) (M:=fun _ _ _ => 0)
    ⟨fun w y hy => (h.read w y hy).mul (f.over w)⟩ (fun _ _ _ _ _ => IntE.lit _ 0)
  ((diagonal m h d).add (shift m h v)).add x

theorem center {d : ι → ℕ} (m : AxisE e a) (h : Signal e a u) (r : NatE e n)
    (g : NatE e d) (t : SlotsE e l) :
    WordE e a (fun i => Laurent.center (u i) (n i) (d i) (l i)) :=
  let x := ((t.read 0).add (t.read 1)).add (IntE.natCast g)
  let c := IntE.natCast (((NatE.lit e 2).mul r).add (NatE.lit e 1))
  odd m h r (intTri x.neg) x ((c.mul ((t.read 0).sub (t.read 1))).add (t.read 2))

theorem side {b : ι → Bool} (m : AxisE e a) (h : Signal e a u) (r : NatE e n)
    (g : BoolE e b) (t : SlotsE e l) :
    WordE e a (fun i => Laurent.side (u i) (n i) (b i) (l i)) :=
  let x := (t.read 1).add (IntE.lit _ 1)
  let v := (IntE.natCast (((NatE.lit e 2).mul r).add (NatE.lit e 1))).mul (t.read 0)
  let f := ((intTri (t.read 0)).add (intTri x.neg)).add (x.mul (t.read 2))
  odd m h r f ((t.read 0).add x) (IntE.ite (fun i => b i=true) (by simpa using g)
    ((v.sub (t.read 2)).sub (IntE.lit e 1)) (v.add (t.read 2)))

theorem joined (m : AxisE e a) (g : Signal e a t) (h : Signal e a u) (b : Signal e a v)
    (s : SlotsE e l) :
    WordE e a (fun i => Laurent.joined (t i) (u i) (v i) (l i)) :=
  let c := NatE.lit e 2
  let d := ((diagonal m g c).add (diagonal m h c)).add (diagonal m b (NatE.lit _ 4))
  let f := (half m h (s.read 0)).add (half m g (s.read 1))
  let k := (half m b (s.read 2)).add (half m b (s.read 3))
  d.add (f.add k)

theorem select (c : ι → Prop) [DecidablePred c] (p : BoolE e (fun i => decide (c i)))
    (h : WordE e a w) (k : WordE e a w') :
    WordE e a (fun i => if c i then w i else w' i) := by
  constructor
  intro κ f r d x j
  refine (IntE.ite (fun i => c (r i)) (p.over d) (h.read d x j) (k.read d x j)).congr ?_
  intro i
  split <;> rfl

theorem congr (h : WordE e a w) (eq : ∀ i, w i = w' i) : WordE e a w' := funext eq ▸ h

end WordE
end ECDLP.Tate.Uniform
