import Review.formal.GaussFourier
import Review.formal.GaussShear
import Review.formal.GaussDescent

/-!
# From a bounded integer symplectic word to the dual Gaussian metric

Each Fourier operation contributes its own inverse square root with
the branch specified by complex exponentiation in the right half-plane.
No square root is taken after multiplying the pivots together.
-/

noncomputable section
namespace ECDLP.Gauss
open Complex Matrix ECDLP.Gauss.Metric
open scoped Matrix

namespace Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rotate_list (F : Frame ι) {r : List ι} (hr : r.Nodup) (i : ι) :
    ((F.walk (r.map Move.one)).p i, (F.walk (r.map Move.one)).q i) =
      if i ∈ r then (-F.q i,F.p i) else (F.p i,F.q i) := by
  induction r generalizing F with
  | nil => simp
  | cons j r ih =>
    obtain ⟨hjr,hr⟩ := List.nodup_cons.mp hr
    rw [List.map_cons, walk_cons, ih _ hr]
    by_cases e : i=j
    · subst i
      simp [hjr,move,rotate]
    · simp [e,move,rotate,Matrix.updateRow_ne]

def indices (ι : Type) [Fintype ι] := (Finset.univ : Finset ι).toList

theorem walk_all (F : Frame ι) :
    F.walk ((indices ι).map Move.one) = F.move .all := by
  have eq (i : ι) :
      ((F.walk ((indices ι).map Move.one)).p i,
        (F.walk ((indices ι).map Move.one)).q i) = (-F.q i,F.p i) := by
    unfold indices
    rw [rotate_list F (Finset.nodup_toList _) i]
    simp
  have p : (F.walk ((indices ι).map Move.one)).p = -F.q :=
    Matrix.ext fun i j => congrFun (Prod.mk.inj (eq i)).1 j
  have q : (F.walk ((indices ι).map Move.one)).q = F.p :=
    Matrix.ext fun i j => congrFun (Prod.mk.inj (eq i)).2 j
  exact congrArg₂ Frame.mk p q
end Frame

namespace Packet
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Packet ι}

structure Keeps (s : Packet ι) (F G : Frame ι) (r : ℂ × Packet ι) : Prop where
  valid : r.2.Valid
  nonzero : r.1 ≠ 0
  exact_sum : s.theta = r.1*r.2.theta
  invariant : gram r.2.H G = gram s.H F

def bond (r t : ℂ × Packet ι) : ℂ × Packet ι := (r.1*t.1,t.2)

theorem Keeps.trans {F G L : Frame ι} {r t : ℂ × Packet ι}
    (h : s.Keeps F G r) (g : r.2.Keeps G L t) : s.Keeps F L (bond r t) :=
  ⟨g.valid,mul_ne_zero h.nonzero g.nonzero,
    h.exact_sum.trans (by rw [g.exact_sum, ← mul_assoc]; rfl),
    g.invariant.trans h.invariant⟩

def rotations (s : Packet ι) : List ι → ℂ × Packet ι
  | [] => (1,s)
  | i::r => bond (s.rootFactor i,s.flip i) ((s.flip i).rotations r)

theorem keeps_rotations (hs : s.Valid) (F : Frame ι) (r : List ι) :
    s.Keeps F (F.walk (r.map Move.one)) (s.rotations r) := by
  induction r generalizing s F with
  | nil => exact ⟨hs,one_ne_zero,(one_mul _).symm,rfl⟩
  | cons i r ih =>
    have h : s.Keeps F (F.rotate i) (s.rootFactor i,s.flip i) :=
      ⟨hs.flip i,rootFactor_ne hs i,theta_flip hs i,gram_pivot hs.2 hs.1 F i⟩
    exact h.trans (ih (hs.flip i) (F.rotate i))

def perform (s : Packet ι) : Move ι → ℂ × Packet ι
  | .one i => (s.rootFactor i,s.flip i)
  | .all => s.rotations (Frame.indices ι)
  | .shear K _ => (1,s.twist K)

theorem keeps_perform (hs : s.Valid) (F : Frame ι) (m : Move ι) :
    s.Keeps F (F.move m) (s.perform m) := by
  cases m with
  | one i => exact ⟨hs.flip i,rootFactor_ne hs i,theta_flip hs i,gram_pivot hs.2 hs.1 F i⟩
  | all =>
    rw [← F.walk_all]
    exact keeps_rotations hs F _
  | shear K hk =>
    exact ⟨hs.twist hk, one_ne_zero, (theta_twist s hk).trans (one_mul _).symm,
      gram_shear s.H F hk⟩

def transform (s : Packet ι) : List (Move ι) → ℂ × Packet ι
  | [] => (1,s)
  | m::l => bond (s.perform m) ((s.perform m).2.transform l)

theorem keeps_transform (hs : s.Valid) (F : Frame ι) (l : List (Move ι)) :
    s.Keeps F (F.walk l) (s.transform l) := by
  induction l generalizing s F with
  | nil => exact ⟨hs,one_ne_zero,(one_mul _).symm,rfl⟩
  | cons m l ih =>
    have h := keeps_perform hs F m
    exact h.trans (ih h.valid (F.move m))

theorem dual (hs : s.Valid) {F : Frame ι} (hi : F.Isotropic) (hp : F.Primitive)
    {B : ℕ} (hb : F.Bounded B) :
    ∃ l : List (Move ι),
      l.length ≤ Frame.maxMoves (Fintype.card ι) B ∧
      (∀ m ∈ l, Move.Small (Frame.maxShear (Fintype.card ι) B) m) ∧
      (F.walk l).q = 0 ∧ IsUnit (F.walk l).p.det ∧
      s.Keeps F (F.walk l) (s.transform l) ∧
      (s.transform l).2.H.map re =
        asR (F.walk l).p * (gram s.H F)⁻¹ * (asR (F.walk l).p)ᵀ := by
  obtain ⟨l,ll,sl,q,u⟩ := Frame.reduce hi hp hb
  have k := keeps_transform hs F l
  refine ⟨l,ll,sl,q,u,k,?_⟩
  rw [← k.invariant]
  exact gram_final k.valid.2 k.valid.1 q u

end Packet
end ECDLP.Gauss

