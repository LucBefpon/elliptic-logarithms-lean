import Review.formal.NumericalSlideCode

/-!
# Register schedule for a full scalar Fourier word
The invariant is supplied for the actual output at each prefix. It
prevents iterating a crude fixed-degree local growth estimate.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Binary
variable {α β : Type} {y : α} {r : β} {s j h : ℕ}
open Prog
namespace Scalar
open Matrix Finset
open scoped Matrix
variable {d s₀ : ℕ} {P : QPacket (Fin d)} {X : Fin d → ℤ}

open QPacket
variable {L : Word d}

def wordRun (P : QPacket (Fin d)) : Word d → Prog (List Pair × QPacket (Fin d))
  | [] => pure ([],P)
  | .one i :: l => do
    let u ← turnRun P i
    let y ← wordRun u.2 l
    pure (u.1::y.1,y.2)
  | .shear K _ :: l => do
    let p ← slideRun P K
    wordRun p l
  | .all :: l => wordRun P l

def letterTime (d : ℕ) := turnTime d+slideTime d

def letterWord (d a b : ℕ) := turnWord a+slideWord d a b

theorem word_ok (h : ∀ l, l <+: L → Encoded (P.run l).2 (2^a))
    (e : ∀ m ∈ L, Move.Small (2^b) m) :
    Check (wordRun P L) (P.run L) (L.length*letterTime d) (letterWord d a b) := by
  induction L generalizing P with
  | nil => rw [wordRun,run]; exact Check.pure rfl
  | cons m l ih =>
    have entry : Encoded P (2^a) := h [] List.nil_prefix
    have rest (n) (j : n ∈ l) := e n (List.mem_cons_of_mem _ j)
    have tail (k) (g : k <+: l) : Encoded (P.run (m::k)).2 (2^a) := by
      apply h
      obtain ⟨t,rfl⟩ := g
      exact ⟨t,rfl⟩
    rw [List.length_cons,Nat.succ_mul]
    cases m with
    | all =>
      rw [wordRun,run]
      exact (ih (P:=P) (fun k g => tail k g) rest).up (by omega) le_rfl
    | one i =>
      rw [wordRun,run]
      have k := ih (P:=(P.turn i).cache) (fun k g => tail k g) rest
      refine Check.seq ((turn_ok entry i).up le_rfl (by unfold letterWord;omega))
        (s:=l.length*letterTime d) ?_ (by unfold letterTime;omega)
      refine Check.seq k (s:=0) ?_ le_rfl
      exact Check.pure rfl
    | shear K _ =>
      rw [wordRun,run]
      have sm : ZLimit K (2^b) := e _ (List.mem_cons_self ..)
      refine Check.seq ((slide_ok entry sm).up le_rfl (by unfold letterWord;omega))
        (s:=l.length*letterTime d) ?_ (by unfold letterTime;omega)
      exact ih (P:=(P.slide K).cache) (fun k g => tail k g) rest

def pathRun (P : QPacket (Fin d)) (L : Word d) : Prog (Radical × QPacket (Fin d)) := do
  let y ← wordRun P L
  let r ← accumulate (false,(1,0)) y.1
  pure (r,y.2)

def pathTime (d b : ℕ) := moveCount d b*letterTime d+9*moveCount d b

def pathWord (d a b : ℕ) :=
  letterWord d (Cost.wordBits d a b) (shearBits d b)+radicalBits d a b

theorem path_ok {F : Frame (Fin d)} {B : ℕ} (h : Encoded P (2^a)) (v : P.val.Valid)
    (g : P.val.Good F) (hf : F.Bounded B) (l : Fits B b) :
    let L := F.select B
    Check (pathRun P L) (foldRoot (P.run L).1,(P.run L).2)
      (pathTime d b) (pathWord d a b) := by
  obtain ⟨len,sm,sc,_,_⟩ := Frame.select_spec g.1 g.2.1 hf
  have m := len.trans (l.moves d)
  have f := (P.run_eq v sc).2.2.2.trans m
  have small (x) (e : x ∈ F.select B) : Move.Small (2^shearBits d b) x := by
    have p := sm x e
    cases x with
    | all | one => trivial
    | shear K _ =>
      exact fun i j => (p i j).trans (Int.ofNat_le.mpr (l.shear d))
  obtain ⟨pre,piv,_⟩ := word_size h v g hf l
  dsimp only [pathRun,pathTime,pathWord]
  refine Check.seq ((word_ok pre small).up (Nat.mul_le_mul_right _ m) (by omega))
    (s:=9*moveCount d b) ?_ le_rfl
  refine Check.seq ((fold_ok piv).up (Nat.mul_le_mul_left _ f) ?_) (s:=0) ?_ le_rfl
  · exact le_trans (Nat.mul_le_mul_right _ f) (Nat.le_add_left _ _)
  · exact Check.pure rfl

end Scalar
end ECDLP.Numerics.Cost
