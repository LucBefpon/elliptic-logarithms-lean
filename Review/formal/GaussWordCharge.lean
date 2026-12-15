import Review.formal.GaussCofactorCharge
import Review.formal.GaussPacketBits

/-!
# Integer frame words as inputs to binary rational inversion
-/

namespace ECDLP.Gauss
open Matrix ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open scoped Matrix

variable {d N k B S b u : ℕ} {F : Frame (Fin d)} {l r : List (Move (Fin d))}

theorem Quotient.ZLimit.as_range {T : DLog.Realization.ZMat d} (h : ZLimit T (2^b))
    (r : d ≤ N) : Range (liftQ T) N b 0 := by
  refine ⟨r,h.toQ,1,Nat.one_pos,Fits.one,?_⟩
  intro i j
  exact ⟨T i j,by simp [liftQ]⟩

theorem Quotient.liftQ_unit_inv {T : DLog.Realization.ZMat d} (h : IsUnit T) :
    DLog.RationalGeometry.inverse (liftQ T) = liftQ T⁻¹ := by
  rw [DLog.RationalGeometry.inverse_eq]
  apply Matrix.inv_eq_right_inv
  rw [← liftQ_mul, Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp h),liftQ_one]

namespace Frame

def selectedWordBits (d b : ℕ) := wordBits d b (shearBits d b) (moveCount d b)

theorem eval_height (hb : F.Bounded B) (hl : l.length ≤ N) (sm : ∀ m ∈ l, Move.Small S m)
    (w : Fits B b) (f : Fits S u) :
    (F.eval l).Bounded (2^(wordBits d b u N)) := by
  rw [eval_eq]
  have h := Packet.walk_cap hb hl sm
  rw [Fintype.card_fin] at h
  exact h.mono (w.word f d N)

theorem eval_range (hb : F.Bounded B) (hl : l.length ≤ N) (sm : ∀ m ∈ l, Move.Small S m)
    (w : Fits B b) (f : Fits S u) :
    Range (liftQ (F.eval l).pᵀ) d (wordBits d b u N) 0 :=
  ZLimit.as_range (fun i j => (eval_height hb hl sm w f j i).1) le_rfl

theorem select_height (h : F.Isotropic) (hp : F.Primitive) (hb : F.Bounded B) (w : Fits B b)
    (hr : r <+: F.select B) : (F.eval r).Bounded (2^(selectedWordBits d b)) := by
  obtain ⟨hl,sm,_⟩ := select_spec h hp hb
  exact eval_height hb (hr.length_le.trans (hl.trans (w.moves d)))
    (fun m hm => sm m (hr.mem hm)) w (w.shear d)

theorem select_range (h : F.Isotropic) (hp : F.Primitive) (hb : F.Bounded B) (w : Fits B b) :
    Range (liftQ (F.eval (F.select B)).pᵀ) d (selectedWordBits d b) 0 := by
  obtain ⟨hl,sm,_⟩ := select_spec h hp hb
  exact eval_range hb (hl.trans (w.moves d)) sm w (w.shear d)

theorem select_inverse (h : F.Isotropic) (hp : F.Primitive) (hb : F.Bounded B) (w : Fits B b)
    (p : Binary.elimWidth d (selectedWordBits d b) 0 ≤ k) :
    let T := (F.eval (F.select B)).pᵀ
    Binary.read (Binary.inverse k d (liftQ T)).1 = liftQ T⁻¹ ∧
    (Binary.inverse k d (liftQ T)).2 ≤ Binary.invCap d k := by
  have hu : IsUnit (F.eval (F.select B)).pᵀ := by
    rw [eval_eq,Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
    exact (select_spec h hp hb).2.2.2.2
  obtain ⟨x,y⟩ := Binary.inverse_spec (select_range h hp hb w) p
  exact ⟨x.trans (liftQ_unit_inv hu),y⟩

end Frame
end ECDLP.Gauss
