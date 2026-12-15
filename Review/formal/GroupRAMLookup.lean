import Review.formal.GroupRAMWindow

/-!
Uniform window evaluation from the highest bits down to the requested
signed index, and the corresponding indexed public-data interface.
No nonvanishing or membership hypothesis is used.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth Tate Tate.RankTwo Tate.Schedule.Exec WeierstrassCurve
variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
    {F : ι → Extension} {W : ∀ i, Affine (F i).K}
    {P Q : ∀ i, (W i).Point} {v : ι → Index}

theorem PointE.ordinate (a : PointE e (F:=F) (W:=W) P) :
    FieldE e (F:=F) (fun i => Curve.y (P i)) := by
  refine a.y.change ?_
  intro i
  cases P i <;> rfl

namespace BankE
variable (B : BankE e F)
include B

theorem window (w : CurveE e (F:=F) W)
    (a : PointE e (F:=F) (W:=W) P) (b : PointE e (F:=F) (W:=W) Q)
    (h : Vector2E e v) :
    WindowE e (F:=F) (fun i => RankTwo.make (Curve.cubic (W i))
      (inputs Curve.coords (P i) (Q i)) (·⁻¹) (bits (v i)) (v i)) := by
  let n := fun i => bits (v i)
  have hn : NatE e n := h.length
  have small : Poly e.s n := by
    have p := (h.x.natAbs.max h.y.natAbs).width
    exact p.down fun i => le_of_eq (by rw [Parameters.bits,Nat.log2_eq_log_two]; rfl)
  let z := fun i k => RankTwo.make (Curve.cubic (W i))
    (inputs Curve.coords (P i) (Q i)) (·⁻¹) k (Vector2E.slice (v i) (n i-k))
  let x := fun i k => Extension.window (z i k)
  have room : ShortStates e n x :=
    (B.lift (Over.pull e (row (n:=n)))).windowRoom (fun j => z j.1 (col j))
  have start : WindowE e (F:=F) (fun i => z i 0) := by
    have y := h.sliceE (hn.sub (NatE.lit _ 0)) (small.down fun _ => Nat.sub_le ..)
    apply WindowE.tabulate (g:=fun i t => RankTwo.tiny (Curve.cubic (W i))
      (inputs Curve.coords (P i) (Q i)) (·⁻¹) (Vector2E.slice (v i) (n i-0)+t))
    exact fun t => B.tiny w a b (y.add (Vector2E.lit e t))
  refine (Build.fold hn small.time x start room ?_).congr ?_
  · let f := visit hn room
    let g := visit_over hn room
    let center := fun j : Rows n => Vector2E.slice (v j.1) (n j.1-(col j+1))
    have pos : Vector2E f center := (h.lift g).sliceE
      (NatE.sub (hn.lift g) ((visit_index hn room).add (NatE.lit _ 1)))
      ((g.poly small).down fun _ => Nat.sub_le ..)
    have old : WindowE f (F:=fun j => F j.1) (fun j => RankTwo.make (Curve.cubic (W j.1))
        (inputs Curve.coords (P j.1) (Q j.1)) (·⁻¹) (col j) (floorHalf (center j))) := by
      refine (visit_state hn room).congr ?_
      intro j
      have u : n j.1-(col j+1)+1=n j.1-col j := by
        have q : col j<n j.1 := col_lt j
        omega
      dsimp only [center,x,z,row]
      rw [Vector2E.slice_succ,u]
    exact WindowE.tabulate (F:=fun j => F j.1)
      (g:=fun j t => RankTwo.cell (Curve.cubic (W j.1))
        (inputs Curve.coords (P j.1) (Q j.1)) (·⁻¹)
        (RankTwo.make (Curve.cubic (W j.1)) (inputs Curve.coords (P j.1) (Q j.1))
          (·⁻¹) (col j) (floorHalf (center j))) (floorHalf (center j)) (center j+t))
      (fun t => (B.lift g).cell (w.over g) (a.over g) (b.over g) old pos.lower
        (pos.add (Vector2E.lit f t)))
  · intro i
    dsimp only [x,z]
    rw [Nat.sub_self,Vector2E.slice_zero]

theorem lookup (w : CurveE e (F:=F) W)
    (a : PointE e (F:=F) (W:=W) P) (b : PointE e (F:=F) (W:=W) Q)
    (h : Vector2E e v) :
    CoordE e (F:=F) (fun i => Curve.lookup (P i) (Q i) (v i)) :=
  (B.window w a b h).fst.fst

theorem publicData (w : CurveE e (F:=F) W)
    (a : PointE e (F:=F) (W:=W) P) (b : PointE e (F:=F) (W:=W) Q)
    {I : ι → Type} [∀ i, DecidableEq (I i)] {axis : ∀ i, Axes (I i)}
    {A : ∀ i, (I i → ℤ) →+ Index}
    (basis : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ t : ∀ j, I (r j), NatE f (fun j => ((axis (r j)).enum.symm (t j)).val) →
      Vector2E f (fun j => A (r j) (Lattice.basis (t j)))) :
    PublicE e (F:=F) (I:=I) axis (fun i => Curve.publicData (P i) (Q i) (A i)) where
  X g t ht := ((B.lift g).coords ((B.lift g).represent (w.over g) (a.over g) (b.over g)
    (basis g t ht))).h
  Y g t ht := ((B.lift g).represent (w.over g) (a.over g) (b.over g) (basis g t ht)).ordinate
  c g t ht := ((B.lift g).lookup (w.over g) (a.over g) (b.over g) (basis g t ht)).den
  cp := by
    intro κ f r g t ht u hu
    have j := (basis g t ht).add (basis g u hu)
    have y : Vector2E f (fun k => A (r k) (Lattice.basis (t k)+Lattice.basis (u k))) := by
      simp only [map_add]
      exact j
    exact ((B.lift g).lookup (w.over g) (a.over g) (b.over g) y).den

end BankE
end ECDLP.RAM

