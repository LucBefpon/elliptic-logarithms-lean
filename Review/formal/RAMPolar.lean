import Review.formal.RAMOracle

/-!
# First-order polarization of an integer-valued phase
Only the generated standard basis points and their sums are requested.
The construction does not use a semantic linear-algebra oracle.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}

variable {e : Env ι} {d T j k : ι → ℕ}
open Laurent Polar

theorem ZVecE.zero (h : NatE e d) (p : Poly e.s d) :
    ZVecE e (fun i => (0 : Vec (Fin (d i)))) := by
  apply VecE.generate h p
  intro κ g ρ w i a
  exact IntE.lit g 0

theorem ZVecE.axis (h : NatE e d) (p : Poly e.s d) (i : ∀ t, Fin (d t))
    (a : NatE e (fun t => (i t).val)) : ZVecE e (fun t => Polar.axis (i t)) := by
  apply VecE.generate h p
  intro κ g ρ w l b
  apply IntE.congr (IntE.ite _ (b.eq (a.lift w)) (IntE.lit _ 1) (IntE.lit _ 0))
  intro u
  simp only [Polar.axis,Pi.single_apply,Fin.val_inj]

theorem ZVecE.add {x y : ∀ t, Vec (Fin (d t))} (a : ZVecE e x) (b : ZVecE e y)
    (h : NatE e d) (p : Poly e.s d) :
    ZVecE e (fun i => x i+y i) := by
  apply VecE.generate h p
  intro κ g ρ w i t
  exact IntE.add ((a.lift w).get i t) ((b.lift w).get i t)

theorem PhaseE.ofEval (len : NatE e d) (dim : SmallDim e.s d)
    (F : ∀ i, Vec (Fin (d i)) → ℤ)
    (val : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ y : ∀ a, Vec (Fin (d (r a))), ZVecE f y → IntE f (fun a => F (r a) (y a)))
    (ht : NatE e T) (hj : NatE e j) (hk : NatE e k) :
    PhaseE e (fun i => Polar.phase (F i) (T i) (j i) (k i)) := by
  let G := fun i => twisted (F i) (j i) (k i)
  have t {κ : Type} {f : Env κ} {r : κ → ι} (w : Over e f r)
      {y : ∀ a, Vec (Fin (d (r a)))} (a : ZVecE f y) :
      IntE f (fun u => G (r u) (y u)) :=
    (IntE.natCast (hk.lift w)).mul ((val w y a).sub (IntE.natCast (hj.lift w)))
  have z : IntE e (fun i => G i 0) := t (Over.refl e) (ZVecE.zero len dim.poly)
  have col {κ : Type} {f : Env κ} {r : κ → ι} (w : Over e f r)
      (a b : ∀ i, Fin (d (r i))) (ha : NatE f (fun i => (a i).val))
      (hb : NatE f (fun i => (b i).val)) :
      IntE f (fun i => Polar.matrix (G (r i)) (a i) (b i)) := by
    have l : NatE f (fun i => d (r i)) := len.lift w
    have p := w.poly dim.poly
    have x := ZVecE.axis l p a ha
    have y := ZVecE.axis l p b hb
    exact (((t w (x.add y l p)).sub (t w x)).sub (t w y)).add (z.lift w)
  let m := IntE.natCast ht
  let q := RatE.natCast ht
  constructor
  · apply MatE.generate len len dim.poly dim.poly
    intro κ f r w a b x y
    have u := (col w a b x y).mod (m.lift w)
    exact ((RatE.lit _ 2).mul (RatE.intCast u)).div (q.lift w)
  · apply VecE.generate len dim.poly
    intro κ f r w a x
    have v := ZVecE.axis (len.lift w) (w.poly dim.poly) a x
    have u := ((IntE.lit _ 2).mul ((t w v).sub (z.lift w))).sub (col w a a x x)
    exact (RatE.intCast (u.mod (m.lift w))).div (q.lift w)
  · exact (RatE.intCast (((IntE.lit _ 2).mul z).mod m)).div q

end ECDLP.RAM

