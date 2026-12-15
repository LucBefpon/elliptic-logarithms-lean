import Review.formal.GaussProbe

/-!
# Effective scalar Fourier word selection

All determinants use pivoted elimination. Every shear and the new
frame are stored before descent continues. No simultaneous transform
is emitted. The counter records determinant probes in the initial
depth-first traversal and in each one- or two-rotation search.
-/
namespace ECDLP.Gauss.Frame
open Matrix
open DLog.FastMatrix (integerDet integerDet_eq integerAdjugate integerAdjugate_eq tabulate tabulate_eq)
open scoped Matrix
variable {d : ℕ} {F : Frame (Fin d)}


def cache (F : Frame (Fin d)) : Frame (Fin d) := ⟨tabulate F.p,tabulate F.q⟩

@[simp] theorem cache_eq (F : Frame (Fin d)) : F.cache = F := by simp [cache]

def eval (F : Frame (Fin d)) : List (Move (Fin d)) → Frame (Fin d)
  | [] => F
  | m::l => (F.move m).cache.eval l

theorem eval_eq (F : Frame (Fin d)) (l : List (Move (Fin d))) : F.eval l = F.walk l := by
  induction l generalizing F with
  | nil => rfl
  | cons m l ih => rw [eval,cache_eq,ih,walk_cons]

def fastCorrection (F : Frame (Fin d)) : Matrix (Fin d) (Fin d) ℤ :=
  let a := integerDet F.q
  let adj := tabulate (integerAdjugate F.q)
  let r := tabulate (F.p * adj)
  tabulate (Matrix.of fun i j => nearest (r i j) a)

theorem fastCorrection_eq (F : Frame (Fin d)) : F.fastCorrection = F.correction := by
  simp [fastCorrection,integerDet_eq,integerAdjugate_eq,correction,num]

def shearMove (F : Frame (Fin d)) : Move (Fin d) :=
  let K := F.fastCorrection
  if h : Kᵀ = K then .shear K h else .shear 0 (by simp)

theorem shearMove_eq (h : F.Isotropic) (hn : F.q.det ≠ 0) :
    F.shearMove = Move.shear F.correction (correction_symm h hn) := by
  simp [shearMove,fastCorrection_eq,correction_symm h hn]

theorem move_shear (h : F.Isotropic) (hn : F.q.det ≠ 0) :
    F.move F.shearMove = F.center := by
  rw [shearMove_eq h hn]
  rfl

theorem range_swap (F : Frame (Fin d)) :
    (F.walk ((List.finRange d).map Move.one)).q = F.p := by
  ext i j
  have e := rotate_list F (List.nodup_finRange d) i
  rw [ite_eq_left (List.mem_finRange i)] at e
  exact congrFun (Prod.mk.inj e).2 j

structure Choice (d : ℕ) where
  word : List (Move (Fin d))
  probes : ℕ

def descentChoice : ℕ → Frame (Fin d) → Choice d
  | 0, _ => ⟨[],0⟩
  | t+1, G =>
    let m := G.shearMove
    let C := (G.move m).cache
    let a := probe (halved (integerDet C.q)) 2 C
    match a.path with
    | none => ⟨m::(List.finRange d).map Move.one,a.probes⟩
    | some r =>
      let k := r.map Move.one
      let w := descentChoice t (C.eval k)
      ⟨m::(k++w.word),a.probes+w.probes⟩

theorem descentCost (t : ℕ) (F : Frame (Fin d)) :
    (descentChoice t F).probes ≤ t * (d+1)^2 := by
  induction t generalizing F with
  | zero => simp [descentChoice]
  | succ t ih =>
    let C := (F.move F.shearMove).cache
    have b := probe_cost (halved (integerDet C.q)) 2 C
    rw [descentChoice,Nat.succ_mul,Nat.add_comm]
    split
    · exact b.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add b (ih _)

theorem descent_eq (h : F.Isotropic) (hn : F.q.det ≠ 0) (t : ℕ) :
    (descentChoice (t+1) F).word =
      match F.center.pairRotations with
      | none => F.shearMove::(List.finRange d).map Move.one
      | some r => F.shearMove::(r.map Move.one ++
          (descentChoice t (F.center.walk (r.map Move.one))).word) := by
  rw [descentChoice]
  simp only [cache_eq,move_shear h hn, pairRotations]
  split <;> simp [eval_eq]

def ScalarWord (S : ℕ) (l : List (Move (Fin d))) :=
  ∀ m ∈ l, Move.Small S m ∧ m ≠ Move.all

theorem scalar_rotations (S : ℕ) (r : List (Fin d)) : ScalarWord S (r.map Move.one) := by
  intro m hm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact ⟨trivial,by simp⟩

theorem ScalarWord.append {S : ℕ} {l r : List (Move (Fin d))}
    (hl : ScalarWord S l) (hr : ScalarWord S r) : ScalarWord S (l++r) := by
  intro m hm
  exact (List.mem_append.mp hm).elim (hl _) (hr _)

theorem ScalarWord.cons {S : ℕ} {l : List (Move (Fin d))} {m : Move (Fin d)}
    (hl : ScalarWord S l) (hm : Move.Small S m ∧ m ≠ Move.all) : ScalarWord S (m::l) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|e
  · exact hm
  · exact hl u e

theorem descent_spec (h : F.Isotropic) (hn : F.q.det ≠ 0)
    {B : ℕ} (hb : F.Height B) (t : ℕ) (ht : |F.q.det| < 2^t) :
    let l := (descentChoice t F).word
    l.length ≤ 3*t + d ∧ ScalarWord (d.factorial * B) l ∧ (F.walk l).q = 0 := by
  induction t generalizing F with
  | zero =>
    rw [pow_zero] at ht
    have := abs_pos.mpr hn
    omega
  | succ t ih =>
    have hm : Move.Small (d.factorial*B) F.shearMove ∧ F.shearMove ≠ .all := by
      rw [shearMove_eq h hn]
      exact ⟨by simpa only [Move.Small,Fintype.card_fin] using hb.correction hn,by simp⟩
    have iso : F.center.Isotropic := (move_shear h hn) ▸ h.move F.shearMove
    rw [descent_eq h hn]
    cases e : F.center.pairRotations with
    | none =>
      refine ⟨by simp,(scalar_rotations _ _).cons hm,?_⟩
      rw [walk_cons,move_shear h hn,range_swap]
      exact pairRotations_miss iso hn (center_bound hn) e
    | some r =>
      obtain ⟨lr,nz,dec⟩ := pairRotations_hit e
      change 2*|(F.center.walk (r.map Move.one)).q.det| ≤ |F.q.det| at dec
      rw [pow_succ] at ht
      have ht' : |(F.center.walk (r.map Move.one)).q.det| < 2^t := by linarith
      have bd := hb.after hn r (by linarith [abs_nonneg (F.center.walk (r.map Move.one)).q.det])
      obtain ⟨lw,sw,endw⟩ := ih (iso.walk _) nz bd ht'
      refine ⟨?_,((scalar_rotations _ _).append sw).cons hm,?_⟩
      · simp only [List.length_cons,List.length_append,List.length_map]
        omega
      · rw [walk_cons,move_shear h hn,walk_append]
        exact endw

end ECDLP.Gauss.Frame
