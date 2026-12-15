import Review.formal.GroupRAMCoordinate

/-! Addressing the four-cell Kummer window by two signed binary coordinates. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth Tate Tate.RankTwo WeierstrassCurve
variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
    {F : ι → Extension} {W : ∀ i, Affine (F i).K}
    {P Q : ∀ i, (W i).Point} {v u : ι → Index}
    {z : ∀ i, Window (F i).K}

structure Vector2E (e : Env ι) (v : ι → Index) : Prop where
  x : IntE e (fun i => v i 0)
  y : IntE e (fun i => v i 1)

namespace Vector2E

theorem lift (a : Vector2E e v) (w : Over e d r) :
    Vector2E d (fun j => v (r j)) := ⟨a.x.lift w,a.y.lift w⟩

theorem lit (e : Env ι) (t : Index) : Vector2E e (fun _ => t) :=
  ⟨IntE.lit _ _,IntE.lit _ _⟩

theorem add (a : Vector2E e v) (b : Vector2E e u) :
    Vector2E e (fun i => v i+u i) := ⟨a.x.add b.x,a.y.add b.y⟩

theorem sub (a : Vector2E e v) (b : Vector2E e u) :
    Vector2E e (fun i => v i-u i) := ⟨a.x.sub b.x,a.y.sub b.y⟩

theorem lower (a : Vector2E e v) : Vector2E e (fun i => floorHalf (v i)) :=
  ⟨a.x.div (IntE.lit _ 2),a.y.div (IntE.lit _ 2)⟩

theorem upper (a : Vector2E e v) : Vector2E e (fun i => ceilHalf (v i)) :=
  a.sub a.lower

theorem first (a : Vector2E e v) : BoolE e (fun i => decide (v i 0=0)) :=
  a.x.eq (IntE.lit _ 0)

theorem second (a : Vector2E e v) : BoolE e (fun i => decide (v i 1=0)) :=
  a.y.eq (IntE.lit _ 0)

theorem isZero (a : Vector2E e v) : BoolE e (fun i => decide (v i=0)) := by
  refine (a.first.and a.second).congr ?_
  intro i
  rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h => RankTwo.ext h.1 h.2,fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩

theorem length (a : Vector2E e v) : NatE e (fun i => bits (v i)) :=
  (a.x.natAbs.max a.y.natAbs).bitLength.congr fun i => by
    rw [Parameters.bits,Nat.log2_eq_log_two,bits]

def slice (v : Index) (n : ℕ) : Index := fun j => v j / ((2^n:ℕ):ℤ)

theorem slice_zero (v : Index) : slice v 0=v := by ext; simp [slice]

theorem slice_succ (v : Index) (n : ℕ) :
    floorHalf (slice v n)=slice v (n+1) := by
  funext j
  rw [floorHalf,slice,slice,Int.ediv_ediv_of_nonneg (by positivity),Nat.pow_succ]
  simp only [Nat.cast_mul,Nat.cast_ofNat]

theorem sliceE (a : Vector2E e v) {n : ι → ℕ} (h : NatE e n)
    (p : Poly e.s n) : Vector2E e (fun i => slice (v i) (n i)) := by
  have z := IntE.natCast ((NatE.lit e 2).pow h p)
  exact ⟨a.x.div z,a.y.div z⟩

end Vector2E

def Extension.window {F : Extension} (z : Window F.K) :=
  Data.pair (.pair (coord z.c00) (coord z.c01)) (.pair (coord z.c10) (coord z.c11))

abbrev WindowE (e : Env ι) {F : ι → Extension} (z : ∀ i, Window (F i).K) :=
  Build e (fun i => Extension.window (z i))

theorem WindowE.read (a : WindowE e (F:=F) z) (b : Vector2E e v) :
    CoordE e (F:=F) (fun i => (z i).read (v i)) := by
  have p : CoordE e (F:=F) (fun i => (z i).c00) := a.fst.fst
  have q : CoordE e (F:=F) (fun i => (z i).c01) := a.fst.snd
  have s : CoordE e (F:=F) (fun i => (z i).c10) := a.snd.fst
  have t : CoordE e (F:=F) (fun i => (z i).c11) := a.snd.snd
  exact CoordE.ite (fun i => v i 0=0) b.first
    (CoordE.ite (fun i => v i 1=0) b.second p q)
    (CoordE.ite (fun i => v i 1=0) b.second s t)

theorem WindowE.tabulate {g : ∀ i, Index → Coordinate (F i).K}
    (h : ∀ a, CoordE e (F:=F) (fun i => g i a)) :
    WindowE e (F:=F) (fun i => Window.tabulate (g i)) :=
  ((h 0).pair (h (Lattice.basis 1))).pair
    ((h (Lattice.basis 0)).pair (h (Lattice.basis 0+Lattice.basis 1)))

namespace BankE
variable (B : BankE e F)
include B

theorem windowRoom (z : ∀ i, Window (F i).K) :
    Poly e.s (fun i => (Extension.window (z i)).size) :=
  ((((B.coordRoom (fun i => (z i).c00)).add (B.coordRoom (fun i => (z i).c01))).add
    (Bound.lit _ 1)).add
    (((B.coordRoom (fun i => (z i).c10)).add (B.coordRoom (fun i => (z i).c11))).add
      (Bound.lit _ 1))).add (Bound.lit _ 1)

theorem represent (w : CurveE e (F:=F) W)
    (a : PointE e (F:=F) (W:=W) P) (b : PointE e (F:=F) (W:=W) Q)
    (j : Vector2E e v) : PointE e (F:=F) (W:=W)
      (fun i => RankTwo.represent (P i) (Q i) (v i)) :=
  B.pointAdd w (B.pointZMul w j.x a) (B.pointZMul w j.y b)

theorem tiny (w : CurveE e (F:=F) W)
    (a : PointE e (F:=F) (W:=W) P) (b : PointE e (F:=F) (W:=W) Q)
    (j : Vector2E e v) : CoordE e (F:=F)
      (fun i => RankTwo.tiny (Curve.cubic (W i)) (inputs Curve.coords (P i) (Q i))
        (·⁻¹) (v i)) := by
  have p := B.coords a
  have q := B.coords b
  have s := B.coords (B.pointAdd w a b)
  have t := B.coordAdd w p q s
  exact CoordE.ite (fun i => v i 0=0) j.first
    (CoordE.ite (fun i => v i 1=0) j.second B.coordZero q)
    (CoordE.ite (fun i => v i 1=0) j.second p
      (CoordE.ite (fun i => v i 0=v i 1) (j.x.eq j.y) s t))

theorem cell (w : CurveE e (F:=F) W)
    (a : PointE e (F:=F) (W:=W) P) (b : PointE e (F:=F) (W:=W) Q)
    (win : WindowE e (F:=F) z) (center : Vector2E e u) (j : Vector2E e v) :
    CoordE e (F:=F) (fun i => RankTwo.cell (Curve.cubic (W i))
      (inputs Curve.coords (P i) (Q i)) (·⁻¹) (z i) (u i) (v i)) := by
  have p := win.read (j.upper.sub center)
  have q := win.read (j.lower.sub center)
  have h := j.upper.sub j.lower
  exact CoordE.ite (fun i => ceilHalf (v i)-floorHalf (v i)=0) h.isZero
    (B.coordDbl w p) (B.coordAdd w p q (B.tiny w a b h))

end BankE
end ECDLP.RAM

