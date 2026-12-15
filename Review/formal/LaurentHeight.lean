import Review.formal.LaurentBox

/-!
# Integer heights at every gate

A small compositional estimate in base H+4. The same bound applies on
the box and at the finite-difference probes. All powers are absolute
constants independent of the number of input coordinates.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open Tate

def Tiny (H n : ℕ) (x : ℤ) := x.natAbs ≤ (H+4)^n

namespace Tiny
variable {H n m : ℕ} {x y : ℤ}

theorem up (h : Tiny H n x) (le : n ≤ m) : Tiny H m x :=
  Nat.le_trans h (Nat.pow_le_pow_right (by omega) le)

theorem base (h : x.natAbs ≤ H+4) : Tiny H 1 x := by
  simpa only [Tiny,pow_one] using h

theorem nat {i : ℕ} (h : i ≤ H) : Tiny H 1 (i:ℤ) := base (by omega)

theorem zero (H n : ℕ) : Tiny H n 0 := Nat.zero_le _
theorem one (H : ℕ) : Tiny H 0 1 := le_rfl
theorem two (H : ℕ) : Tiny H 1 2 := base (by omega)
theorem four (H : ℕ) : Tiny H 1 4 := base (by omega)

theorem neg (a : Tiny H n x) : Tiny H n (-x) := by simpa only [Tiny,Int.natAbs_neg] using a

theorem add (a : Tiny H n x) (b : Tiny H m y) : Tiny H (max n m+1) (x+y) := by
  unfold Tiny
  rw [pow_succ]
  have p := a.up (le_max_left n m)
  have q := b.up (le_max_right n m)
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add p q).trans ?_)
  rw [←Nat.mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

theorem sub (a : Tiny H n x) (b : Tiny H m y) : Tiny H (max n m+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem mul (a : Tiny H n x) (b : Tiny H m y) : Tiny H (n+m) (x*y) := by
  unfold Tiny
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul a b

theorem tri (a : Tiny H n x) : Tiny H (n+(max n 0+1)) (Tate.tri x:ℤ) := by
  have e := a.mul (a.sub (one H))
  unfold Tiny at *
  rw [←tri_double,Int.natAbs_mul,show (2:ℤ).natAbs=2 by rfl] at e
  omega

theorem odd (a : Tiny H 1 x) : Tiny H 3 (2*x+1) := ((two H).mul a).add (one H)

theorem g {m : ℕ} (a : m ≤ H) : Tiny H 5 ((4*Cubic.g m:ℕ):ℤ) := by
  unfold Cubic.g
  push_cast
  have b := nat a
  exact (four H).mul (((b.mul b).add (b.mul b)).add ((two H).mul b))

end Tiny

variable {H : ℕ} {I : Type} {n m : ℕ} {g v w : Vec I} {s : Slots}

def Limited (H n : ℕ) (e : Word I) := ∀ i, Tiny H n (e i)

namespace Limited

theorem up {e : Word I} (a : Limited H n e) (le : n ≤ m) : Limited H m e :=
  fun i => (a i).up le

theorem add {e f : Word I} (a : Limited H n e) (b : Limited H m f) :
    Limited H (max n m+1) (e+f) := fun i => (a i).add (b i)

theorem basic {z t : ℤ} {A : I → I → ℤ}
    (a : Tiny H n z) (b : Tiny H n t) (p : ∀ i, Tiny H n (v i))
    (q : ∀ i j, Tiny H n (A i j)) : Limited H n (word z t v A) := by
  rintro ((_|_)|i|⟨i,j⟩)
  · exact a
  · exact b
  · exact p i
  · exact q i j

theorem diagonal {k : ℕ} (p : ∀ i, Tiny H n (v i)) (q : Tiny H m (k:ℤ)) :
    Limited H (m+(n+n)) (diag v k) :=
  basic (Tiny.zero ..) (Tiny.zero ..) (fun _ => Tiny.zero ..) (fun i j => q.mul ((p i).mul (p j)))

theorem single {a : ℤ} (p : ∀ i, Tiny H 3 (v i)) (q : Tiny H 1 a) :
    Limited H 7 (half v a) :=
  basic (q.tri.up (by decide)) (q.up (by decide))
    (fun i => (p i).mul ((Tiny.two H).mul (((Tiny.two H).mul q).sub (Tiny.one H))))
    (fun _ _ => Tiny.zero ..)

theorem product (p : ∀ i, Tiny H 3 (g i)) (q : ∀ i, Tiny H 3 (v i))
    (r : ∀ i, Tiny H 3 (w i)) (h : ∀ i, Tiny H 1 (s i)) : Limited H 10 (joined g v w s) :=
  (((diagonal (k:=2) p (Tiny.two H)).add (diagonal (k:=2) q (Tiny.two H))).add
    (diagonal (k:=4) r (Tiny.four H))).add
    (((single q (h 0)).add (single p (h 1))).add ((single r (h 2)).add (single r (h 3))))

theorem multiple {a b u : ℤ} (p : ∀ i, Tiny H 1 (v i)) (q : m ≤ H)
    (ha : Tiny H 8 a) (hb : Tiny H 3 b) (hu : Tiny H 6 u) :
    Limited H 10 (odd v m a b u) := by
  have c : Tiny H 3 ((2*m+1:ℕ):ℤ) := by push_cast; exact (Tiny.nat q).odd
  have y : Limited H 6 (shift v (2*(1-((2*m+1:ℕ):ℤ)))) :=
    basic (Tiny.zero ..) (Tiny.zero ..)
      (fun i => (p i).mul ((Tiny.two H).mul ((Tiny.one H).sub c))) (fun _ _ => Tiny.zero ..)
  have z : Limited H 8 (word a b (fun i => v i*(4*u)) 0) :=
    basic ha (hb.up (by decide)) (fun i => (p i).mul ((Tiny.four H).mul hu))
      (fun _ _ => Tiny.zero ..)
  exact (((diagonal p (Tiny.g q)).add y).add z).up (by decide)

theorem central {e : ℕ} (p : ∀ i, Tiny H 1 (v i)) (q : m ≤ H)
    (l : e ≤ 1) (h : ∀ i, Tiny H 1 (s i)) : Limited H 10 (center v m e s) := by
  have c : Tiny H 3 ((2*m+1:ℕ):ℤ) := by push_cast; exact (Tiny.nat q).odd
  have a := ((h 0).add (h 1)).add (Tiny.base (show (e:ℤ).natAbs ≤ H+4 by omega))
  exact multiple p q (a.neg.tri.up (by decide)) a ((c.mul ((h 0).sub (h 1))).add (h 2))

theorem sides (p : ∀ i, Tiny H 1 (v i)) (q : m ≤ H) (neg : Bool) (h : ∀ i, Tiny H 1 (s i)) :
    Limited H 10 (side v m neg s) := by
  have c : Tiny H 3 ((2*m+1:ℕ):ℤ) := by push_cast; exact (Tiny.nat q).odd
  have r := (h 1).add (Tiny.one H)
  have a := (((h 0).tri.add r.neg.tri).add (r.mul (h 2)))
  have y := c.mul (h 0)
  cases neg
  · exact multiple p q (a.up (by decide)) ((h 0).add r) ((y.add (h 2)).up (by decide))
  · exact multiple p q (a.up (by decide)) ((h 0).add r) ((y.sub (h 2)).sub (Tiny.one H))

end Limited
end ECDLP.Laurent
