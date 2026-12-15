import Review.formal.GroupRAMAnswer
import Review.formal.RAMPowers
import Review.formal.GroupWorkIntegers

/-! Both signed Bézout coefficients by an explicitly clocked loop. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.Work.Euclid Parameters

variable {ι : Type} {e : Env ι} {n m b : ι → ℕ}

theorem polyPair {s : Scale ι} {x y : ι → Data} (a : Poly s (fun i => (x i).size))
    (b : Poly s (fun i => (y i).size)) :
    Poly s (fun i => (Data.pair (x i) (y i)).size) := (a.add b).add (Bound.lit _ 1)

theorem polyNat {s : Scale ι} (a : Poly s b) (h : ∀ i, n i ≤ 2^b i) :
    Poly s (fun i => (Data.n (n i)).size) :=
  (a.add (Bound.lit _ 2)).down fun i => Nat.succ_le_succ (bits_upper (h i))

theorem polyInt {s : Scale ι} {x : ι → ℤ} (a : Poly s b) (h : ∀ i, (x i).natAbs ≤ 2^b i) :
    Poly s (fun i => (encI (x i)).size) :=
  poly_encI ((a.add (Bound.lit _ 1)).down fun i => bits_upper (h i))

namespace Bezout

def enc (x : State) : Data :=
  .pair (.pair (.n x.r) (.pair (encI x.u) (encI x.v)))
    (.pair (.n x.s) (.pair (encI x.x) (encI x.y)))

abbrev Ready (e : Env ι) (x : ι → State) := Build e (fun i => enc (x i))

theorem bound {s : Scale ι} {d : ι → ℕ} {x : ι → State}
    (a : Poly s b) (c : Poly s d) (p : ∀ i, Bounded (x i) (b i) (d i)) :
    Poly s (fun i => (enc (x i)).size) :=
  polyPair
    (polyPair (polyNat a (fun i => (p i).r))
      (polyPair (polyInt c (fun i => (p i).u)) (polyInt c (fun i => (p i).v))))
    (polyPair (polyNat a (fun i => (p i).s))
      (polyPair (polyInt c (fun i => (p i).x)) (polyInt c (fun i => (p i).y))))

theorem advance {x : ι → State} (a : Ready e x) :
    Ready e (fun i => step (x i)) := by
  have r : NatE e (fun i => (x i).r) := a.fst.fst
  have s : NatE e (fun i => (x i).s) := a.snd.fst
  have u : IntE e (fun i => (x i).u) := a.fst.snd.fst
  have v : IntE e (fun i => (x i).v) := a.fst.snd.snd
  have k : IntE e (fun i => (x i).x) := a.snd.snd.fst
  have l : IntE e (fun i => (x i).y) := a.snd.snd.snd
  have q := IntE.natCast (s.div r)
  have t := (s.mod r).pair ((k.sub (q.mul u)).pair (l.sub (q.mul v)))
  refine (Build.ite (fun i => (x i).r=0) (r.eq (NatE.lit e 0)) a (t.pair a.fst)).congr ?_
  intro i
  dsimp only [step]
  split <;> rfl

theorem loop (a : NatE e n) (c : NatE e m) :
    Build e (fun i => Data.pair (encI (Nat.gcdA (n i) (m i))) (encI (Nat.gcdB (n i) (m i)))) := by
  let w := fun i => max (bits (n i)) (bits (m i))
  have wn : NatE e w := a.bitLength.max c.bitLength
  have wp : Poly e.s w := a.width.max c.width
  have first (i : ι) : n i < 2^w i :=
    (show n i < 2^bits (n i) from floor _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left ..))
  have other (i : ι) : m i < 2^w i :=
    (show m i < 2^bits (m i) from floor _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  let f := fun i j => state j (start (n i) (m i))
  have seed : Ready e (fun i => f i 0) :=
    (a.pair ((IntE.lit e 1).pair (IntE.lit e 0))).pair
      (c.pair ((IntE.lit e 0).pair (IntE.lit e 1)))
  have s : Poly e.s (fun i => 2*w i) := (Bound.lit _ 2).mul wp
  have code : Ready e (fun i => f i (2*w i)) := by
    refine Build.steps ((NatE.lit e 2).mul wn) s.time (fun i j => enc (f i j))
      seed ?_ ?_
    · intro κ d r g k lt
      have p : Poly d.s k := (g.poly s).down fun j => (lt j).le
      exact bound (g.poly wp) (p.mul ((g.poly wp).add (Bound.lit _ 1)))
        (fun j => intermediate _ _ (k j) (first (r j)).le (other (r j)).le)
    · intro κ d r g k _ _ old
      exact advance (x:=fun j => f (r j) (k j)) old
  refine code.snd.snd.congr ?_
  intro i
  have z := done (z:=start (n i) (m i)) (first i)
  unfold Work.Euclid.exact start at z
  rw [Nat.xgcdAux_val,Nat.xgcd_val] at z
  exact congrArg (fun q => Data.pair (encI q.2.1) (encI q.2.2)) z

end Bezout

theorem NatE.gcdA (a : NatE e n) (c : NatE e m) :
    IntE e (fun i => Nat.gcdA (n i) (m i)) := (Bezout.loop a c).fst

theorem NatE.gcdB (a : NatE e n) (c : NatE e m) :
    IntE e (fun i => Nat.gcdB (n i) (m i)) := (Bezout.loop a c).snd

theorem IntE.gcdA {x y : ι → ℤ} (a : IntE e x) (c : IntE e y) :
    IntE e (fun i => Int.gcdA (x i) (y i)) := by
  have u := a.natAbs.gcdA c.natAbs
  refine (IntE.ite (fun i => x i<0) (a.lt (IntE.lit e 0)) u.neg u).congr ?_
  intro i
  cases x i <;> simp [Int.gcdA]

theorem NatE.modularInverse (a : NatE e n) (c : NatE e m) (pos : ∀ i, 0<m i) :
    NatE e (fun i => inverse (n i) (m i)) := by
  refine (((a.mod c).gcdA c).mod (IntE.natCast c)).toNat.congr ?_
  intro i
  let : NeZero (m i) := ⟨(pos i).ne'⟩
  simpa only [ZMod.val_natCast,inverse] using val_inverse (n i : ZMod (m i))

end ECDLP.RAM

