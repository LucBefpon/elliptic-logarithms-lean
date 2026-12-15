import Review.formal.GaussProbeCharge

/-!
# Price of the emitted Fourier word and all prefixes

The word is applied to an integer frame. Each shear uses a binary
matrix product. Changes of sign, permutation, subtraction and the
materialized output tables are charged to the linear bookkeeping
passes of the current stage.
-/


namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalLLL (coefficients corrections corrections_apply readTable firstViolation
  sweep read_store sizeReduce)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)
variable {G : QMat n} {H : QMat m} {δ : ℚ} {T : ZMat n}

open DLog.GramMatrix (change onPrefix)
open DLog.Kannan (Step reduce save onTail project tailStep improve finish save_matrix)
open DLog.ReductionSpec (cost loopWork lastWork shorten)
open DLog.RationalLLL (lll gauss)
open DLog.GramShortest (first search vector)

variable {A B D E R P L c j l : ℕ}

open ECDLP.Gauss.Quotient.Table (Block)
variable {t : State n}

variable {F : Frame (Fin d)} {l r : List (Move (Fin d))} {S : ℕ} {u₀ : ℕ}

open DLog.FastMatrix (integerDet integerDet_eq)


structure Path (F : Frame (Fin d)) (l : List (Move (Fin d))) (a b : ℕ) : Prop where
  bound : ∀ r, r <+: l → (F.walk r).Bounded (2^a)
  small : ∀ m ∈ l, Move.Small (2^b) m

theorem Path.start (h : Path F l a b) : F.Bounded (2^a) := h.bound [] List.nil_prefix

theorem Path.head {m : Move (Fin d)} (h : Path F (m::l) a b) :
    Move.Small (2^b) m := h.small _ List.mem_cons_self

theorem Path.tail {m : Move (Fin d)} (h : Path F (m::l) a b) : Path (F.move m) l a b := by
  refine ⟨?_,fun i hi => h.small _ (List.mem_cons_of_mem _ hi)⟩
  intro p hp
  obtain ⟨s,rfl⟩ := hp
  exact h.bound (m::p) ⟨s,rfl⟩

theorem Path.left (h : Path F (l++r) a b) : Path F l a b :=
  ⟨fun p hp => h.bound p (hp.trans (List.prefix_append _ _)),
    fun m hm => h.small m (List.mem_append_left _ hm)⟩

theorem Path.right (h : Path F (l++r) a b) : Path (F.walk l) r a b := by
  refine ⟨?_,fun m hm => h.small m (List.mem_append_right _ hm)⟩
  intro p hp
  rw [← Frame.walk_append]
  obtain ⟨s,rfl⟩ := hp
  exact h.bound (l++p) ⟨s,List.append_assoc _ _ _⟩

theorem Path.selected (h : F.Isotropic) (g : F.Primitive) (r : F.Bounded B) (p : Fits B b) :
    Path F (F.select B) (Frame.selectedWordBits d b) (shearBits d b) := by
  refine ⟨fun l hl => ?_,?_⟩
  · rw [← Frame.eval_eq]
    exact Frame.select_height h g r p hl
  · intro m hm
    have s := (Frame.select_spec h g r).2.1 m hm
    cases m with
    | shear K u => exact fun i j => (p.shear d).int (s i j)
    | one i => trivial
    | all => trivial

def moveCap (d k : ℕ) := zCap d k+bookkeeping d k

def paidMove (k : ℕ) (F : Frame (Fin d)) : Move (Fin d) → Charge (Frame (Fin d))
  | .one i => ⟨(F.rotate i).cache,bookkeeping d k⟩
  | .all => ⟨(F.move .all).cache,bookkeeping d k⟩
  | .shear K _ =>
    let x := zMatrix d k K F.q
    let y : Frame (Fin d) := ⟨F.p-Block.get x.out,F.q⟩
    ⟨y.cache,x.columns+bookkeeping d k⟩

theorem move_spec {m : Move (Fin d)} (h : F.Bounded (2^a)) (t : Move.Small (2^b) m)
    (p : dotWidth d b 0 a 0 ≤ k) :
    (paidMove k F m).out = F.move m ∧ (paidMove k F m).columns ≤ moveCap d k := by
  cases m with
  | one i =>
    rw [paidMove,Frame.move]
    exact ⟨Frame.cache_eq _,Nat.le_add_left _ _⟩
  | all =>
    rw [paidMove]
    exact ⟨Frame.cache_eq _,Nat.le_add_left _ _⟩
  | shear K q =>
    have g : ZLimit F.q (2^a) := fun i j => (h i j).2
    obtain ⟨x,c⟩ := z_matrix (X:=K) t g le_rfl le_rfl le_rfl p
    simp only [paidMove,Frame.cache_eq,x,Frame.move,true_and]
    exact Nat.add_le_add_right c _

def paidEval (k : ℕ) (F : Frame (Fin d)) : List (Move (Fin d)) → Charge (Frame (Fin d))
  | [] => ⟨F,0⟩
  | m::l =>
    let x := paidMove k F m
    let y := paidEval k x.out l
    ⟨y.out,y.columns+x.columns⟩

theorem eval_spec (h : Path F l a b) (p : dotWidth d b 0 a 0 ≤ k) :
    (paidEval k F l).out = F.walk l ∧
    (paidEval k F l).columns ≤ l.length*moveCap d k := by
  induction l generalizing F with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons m l ih =>
    obtain ⟨x,c⟩ := move_spec h.start h.head p
    obtain ⟨y,t⟩ := ih h.tail
    simp only [paidEval,x,y,Frame.walk_cons,List.length_cons,true_and]
    rw [Nat.succ_mul l.length (moveCap d k)]
    exact Nat.add_le_add t c

end ECDLP.Gauss.Quotient.Recursion.Binary
