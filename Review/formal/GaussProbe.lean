import Review.formal.GaussTransform
import DLog.KannanCost

/-!
# A streaming deterministic search for coordinate swaps

The first stage needs no integer kernel or rank subroutine. Search
rotation words in a depth-first traversal, stopping at the first match.
The counter includes the current node and all nodes inspected before
a successful child. Stored lists contain only the winning path.
-/

namespace ECDLP.Gauss.Frame
open Matrix
open DLog.FastMatrix (integerDet integerDet_eq integerAdjugate integerAdjugate_eq tabulate tabulate_eq)
open scoped Matrix
variable {d : ℕ} {F : Frame (Fin d)}


structure Answer (d : ℕ) where
  path : Option (List (Fin d))
  probes : ℕ

def children (f : Fin d → Answer d) : List (Fin d) → Answer d
  | [] => ⟨none,0⟩
  | i::l =>
    let a := f i
    match a.path with
    | some r => ⟨some (i::r),a.probes⟩
    | none =>
      let b := children f l
      ⟨b.path,a.probes+b.probes⟩

def probe (test : Frame (Fin d) → Bool) : ℕ → Frame (Fin d) → Answer d
  | 0, G => ⟨if test G then some [] else none,1⟩
  | t+1, G =>
    if test G then ⟨some [],1⟩
    else
      let a := children (fun i => probe test t (G.rotate i)) (List.finRange d)
      ⟨a.path,a.probes+1⟩

variable {f : Fin d → Answer d} {l r : List (Fin d)} {t : ℕ}
variable {test : Frame (Fin d) → Bool}

theorem children_hit (h : (children f l).path = some r) :
    ∃ i p, (f i).path = some p ∧ r = i::p := by
  induction l with
  | nil => simp [children] at h
  | cons i l ih =>
    rw [children] at h
    cases e : (f i).path with
    | some p =>
      simp [e] at h
      exact ⟨i,p,e,h.symm⟩
    | none =>
      simp only [e] at h
      exact ih h

theorem children_miss (h : (children f l).path = none) (i : Fin d) (hi : i ∈ l) :
    (f i).path = none := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [children] at h
    cases e : (f j).path with
    | some p => simp [e] at h
    | none =>
      simp only [e] at h
      rcases List.mem_cons.mp hi with rfl | hi
      · exact e
      · exact ih h hi

theorem children_cost {C : ℕ} (b : ∀ i, (f i).probes ≤ C) (l : List (Fin d)) :
    (children f l).probes ≤ l.length * C := by
  induction l with
  | nil => simp [children]
  | cons i l ih =>
    rw [children,List.length_cons,Nat.succ_mul]
    cases e : (f i).path <;> simp only <;> have := b i <;> omega

theorem probe_hit (h : (probe test t F).path = some r) :
    r.length ≤ t ∧ test (F.walk (r.map Move.one)) = true := by
  induction t generalizing r F with
  | zero =>
    by_cases e : test F = true
    · simp [probe,e] at h
      simp [h,e]
    · simp [probe,e] at h
  | succ t ih =>
    rw [probe] at h
    split at h
    · rename_i e
      simp only [Option.some.injEq] at h
      simp [← h,e]
    · obtain ⟨i,p,hp,rfl⟩ := children_hit h
      have g := ih hp
      exact ⟨Nat.succ_le_succ g.1,g.2⟩

theorem probe_miss (h : (probe test t F).path = none) (hr : r.length ≤ t) :
    test (F.walk (r.map Move.one)) = false := by
  induction t generalizing r F with
  | zero =>
    have e : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa [probe,e] using h
  | succ t ih =>
    rw [probe] at h
    split at h
    · contradiction
    · rename_i e
      cases r with
      | nil => simpa using e
      | cons i p =>
        exact ih (F:=F.rotate i) (r:=p) (children_miss h i (List.mem_finRange i)) (Nat.le_of_succ_le_succ hr)

theorem probe_cost (test : Frame (Fin d) → Bool) (t : ℕ) (F : Frame (Fin d)) :
    (probe test t F).probes ≤ (d+1)^t := by
  induction t generalizing F with
  | zero => simp [probe]
  | succ t ih =>
    rw [probe]
    split
    · exact Nat.one_le_pow _ _ (by omega)
    · have h := children_cost (f:=fun i => probe test t (F.rotate i))
        (C:=(d+1)^t) (fun _ => ih _) (List.finRange d)
      rw [List.length_finRange] at h
      rw [pow_succ',Nat.succ_mul]
      exact Nat.add_le_add h (Nat.one_le_pow _ _ (by omega))

def nonsingular (F : Frame (Fin d)) := decide (integerDet F.q ≠ 0)

def firstRotations (F : Frame (Fin d)) := (probe nonsingular d F).path.getD []

theorem firstRotations_spec (h : F.Isotropic) (hp : F.Primitive) :
    F.firstRotations.length ≤ d ∧ (F.walk (F.firstRotations.map Move.one)).q.det ≠ 0 := by
  obtain ⟨r,lr,nz⟩ := full h hp
  rw [Fintype.card_fin] at lr
  rw [firstRotations]
  cases e : (probe nonsingular d F).path with
  | none =>
    have m := probe_miss e lr
    simp [nonsingular,integerDet_eq,nz] at m
  | some p =>
    simpa [nonsingular,integerDet_eq] using probe_hit e

def halved (A : ℤ) (F : Frame (Fin d)) :=
  let b := integerDet F.q
  decide (b ≠ 0 ∧ 2*|b| ≤ |A|)

def pairRotations (F : Frame (Fin d)) :=
  (probe (halved (integerDet F.q)) 2 F).path

theorem pairRotations_hit (h : F.pairRotations = some r) :
    r.length ≤ 2 ∧ (F.walk (r.map Move.one)).q.det ≠ 0 ∧
      2*|(F.walk (r.map Move.one)).q.det| ≤ |F.q.det| := by
  rw [pairRotations] at h
  simpa [halved,integerDet_eq] using probe_hit h

theorem pairRotations_miss (h : F.Isotropic) (hn : F.q.det ≠ 0) (hc : F.Centered)
    (m : F.pairRotations = none) : F.p = 0 := by
  apply p_zero_of_num_zero hn
  by_contra e
  obtain ⟨r,lr,nz,a⟩ := pivot h hn hc e
  rw [pairRotations] at m
  have b := probe_miss m lr
  simp [halved,integerDet_eq,nz,a] at b

end ECDLP.Gauss.Frame
