import Review.formal.GaussSelected

/-!
# The bounded, iterative Fourier-word selector
A halted record remains fixed. Its accumulated word is always a
prefix of the reference choice, even at intermediate unsuccessful probes.
-/
namespace ECDLP.Gauss.Selection
variable {d t k : ℕ} {F : Frame (Fin d)}

structure Cursor (d : ℕ) where
  halted : Bool
  frame : Frame (Fin d)
  word : List (Move (Fin d))

def start (F : Frame (Fin d)) : Cursor d :=
  let l := F.firstRotations.map Move.one
  ⟨false,F.walk l,l⟩

def feed (x : Cursor d) (m : Move (Fin d)) (C : Frame (Fin d))
    (r : List (Fin d)) (b : Bool) : Cursor d :=
  let l := r.map Move.one
  ⟨b,C.walk l,x.word ++ (m::l)⟩

def advance (x : Cursor d) : Cursor d :=
  if x.halted then x
  else
    let m := x.frame.shearMove
    let C := x.frame.move m
    match C.pairRotations with
    | none => feed x m C (List.finRange d) true
    | some r => feed x m C r false

def trace (F : Frame (Fin d)) : ℕ → Cursor d
  | 0 => start F
  | k+1 => advance (trace F k)

def rest (x : Cursor d) (t : ℕ) :=
  if x.halted then [] else (Frame.descentChoice t x.frame).word

def completed (x : Cursor d) (t : ℕ) := x.word ++ rest x t

theorem advance_completed (x : Cursor d) (t : ℕ) :
    completed (advance x) t = completed x (t+1) := by
  by_cases h : x.halted = true
  · simp only [advance,h,ite_true,completed,rest]
  · let C := x.frame.move x.frame.shearMove
    cases z : C.pairRotations with
    | none =>
      unfold Frame.pairRotations at z
      unfold C at z
      simp only [completed,advance,h,ite_false,rest,Frame.pairRotations,
        Frame.descentChoice,Frame.cache_eq,z,feed,Bool.false_eq_true,ite_true,List.append_nil]
    | some r =>
      unfold Frame.pairRotations at z
      unfold C at z
      simp only [completed,advance,h,ite_false,rest,Frame.pairRotations,
        Frame.descentChoice,Frame.cache_eq,z,feed,Frame.eval_eq,List.append_assoc,
        List.cons_append,Bool.false_eq_true]

theorem trace_frame (F : Frame (Fin d)) (k : ℕ) :
    (trace F k).frame = F.walk (trace F k).word := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [trace,advance]
    split
    · exact ih
    · dsimp only
      split <;> simp only [feed,Frame.walk_append,Frame.walk_cons,ih]

theorem trace_completed (F : Frame (Fin d)) (k t : ℕ) :
    completed (trace F k) t = completed (start F) (k+t) := by
  induction k generalizing t with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [trace,advance_completed,ih]
    congr 1
    omega

theorem selected (F : Frame (Fin d)) (B : ℕ) :
    completed (start F) (Frame.fuel d B) = F.select B := by
  simp [completed,start,rest,Frame.select,Frame.selectWithCost,Frame.firstRotations,Frame.eval_eq]

theorem partial_word (F : Frame (Fin d)) (B : ℕ) (h : k ≤ Frame.fuel d B) :
    (trace F k).word <+: F.select B := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  rw [← selected,hr,← trace_completed]
  exact List.prefix_append _ _

theorem final_word (F : Frame (Fin d)) (B : ℕ) :
    (trace F (Frame.fuel d B)).word = F.select B := by
  have q := trace_completed F (Frame.fuel d B) 0
  rw [Nat.add_zero,selected] at q
  simpa [completed,rest,Frame.descentChoice] using q

theorem final_frame (F : Frame (Fin d)) (B : ℕ) :
    (trace F (Frame.fuel d B)).frame = F.eval (F.select B) := by
  rw [trace_frame,final_word,Frame.eval_eq]

end ECDLP.Gauss.Selection
