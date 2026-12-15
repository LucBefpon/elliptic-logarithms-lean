import Review.formal.GroupSignedRadix

/-!
Lazy traversal of subsets and signed coefficient patterns. The procedures
make a decision one index at a time. They do not first materialize a list
of all subsets, of all signed patterns or of the candidate progression.
-/
namespace ECDLP.GroupReduction.Signed
open Finset

variable {α : Type*} {b m n seed len j D : ℕ}

def prefer (a : Option α) (later : Unit → Option α) : Option α :=
  match a with
  | some x => some x
  | none => later ()

private theorem prefer_none (a : Option α) (later : Unit → Option α) :
    prefer a later = none ↔ a = none ∧ later () = none := by
  cases a <;> simp [prefer]

private theorem prefer_found {a : Option α} {later : Unit → Option α} {x : α}
    (e : prefer a later = some x) : a = some x ∨ later () = some x := by
  cases a with
  | none => exact Or.inr e
  | some y => exact Or.inl e

def firstSubset : ℕ → (Finset ℕ → Option α) → Option α
  | 0, test => test ∅
  | m+1, test =>
    firstSubset m (fun a => prefer (test a) (fun _ => test (insert m a)))

theorem firstSubset_none (m : ℕ) (test : Finset ℕ → Option α) :
    firstSubset m test = none ↔ ∀ a ⊆ range m, test a = none := by
  induction m generalizing test with
  | zero => simp [firstSubset]
  | succ m ih =>
    rw [firstSubset, ih, range_add_one]
    simp only [prefer_none]
    constructor
    · intro h a sub
      have mem := mem_powerset.mpr sub
      rw [powerset_insert, mem_union, mem_image] at mem
      rcases mem with ha | ⟨c, hc, rfl⟩
      · exact (h a (mem_powerset.mp ha)).1
      · exact (h c (mem_powerset.mp hc)).2
    · intro h a ha
      exact ⟨h a (ha.trans (subset_insert _ _)), h _ (insert_subset_insert m ha)⟩

theorem firstSubset_found {test : Finset ℕ → Option α} {x : α}
    (e : firstSubset m test = some x) : ∃ a ⊆ range m, test a = some x := by
  induction m generalizing test with
  | zero => exact ⟨∅, empty_subset _, e⟩
  | succ m ih =>
    rw [firstSubset] at e
    obtain ⟨a, ha, eq⟩ := ih e
    rw [range_add_one]
    rcases prefer_found eq with h | h
    · exact ⟨a, ha.trans (subset_insert _ _), h⟩
    · exact ⟨insert m a, insert_subset_insert m ha, h⟩

/-- A pair of different subsets defines a nonzero signed polynomial. -/
def firstPattern (m : ℕ) (test : Pattern → Option α) : Option α :=
  firstSubset m fun a => firstSubset m fun c => if a = c then none else test (a,c)

theorem firstPattern_none (m : ℕ) (test : Pattern → Option α) :
    firstPattern m test = none ↔ ∀ z, Valid m z → test z = none := by
  simp only [firstPattern, firstSubset_none]
  constructor
  · intro h z valid
    exact (ite_eq_right valid.2.2).symm.trans (h z.1 valid.1 z.2 valid.2.1)
  · intro h a ha c hc
    split
    · rfl
    · rename_i ne
      exact h (a,c) ⟨ha, hc, ne⟩

theorem firstPattern_found {test : Pattern → Option α} {x : α}
    (e : firstPattern m test = some x) : ∃ z, Valid m z ∧ test z = some x := by
  obtain ⟨a, ha, ea⟩ := firstSubset_found e
  obtain ⟨c, hc, ec⟩ := firstSubset_found ea
  by_cases eq : a = c
  · rw [ite_eq_left eq] at ec
    contradiction
  · rw [ite_eq_right eq] at ec
    exact ⟨(a,c), ⟨ha,hc,eq⟩, ec⟩

def testRadix (m n D : ℕ) : Bool :=
  (firstPattern m (fun z => if (weight n D z).Coprime n then none else some ())).isNone

theorem testRadix_iff (m n D : ℕ) : testRadix m n D = true ↔ Safe m n D := by
  rw [testRadix, Option.isNone_iff_eq_none, firstPattern_none]
  simp [Safe]

/-- Try a bounded progression in descending order. -/
def pickIndex (m n seed : ℕ) : ℕ → Option ℕ
  | 0 => none
  | len+1 =>
    if testRadix m n (candidate seed len) then some len else pickIndex m n seed len

theorem pickIndex_spec (m n seed len : ℕ) :
    match pickIndex m n seed len with
    | none => ∀ j < len, ¬Safe m n (candidate seed j)
    | some j => j < len ∧ Safe m n (candidate seed j) := by
  induction len with
  | zero => simp [pickIndex]
  | succ len ih =>
    rw [pickIndex]
    by_cases pass : testRadix m n (candidate seed len) = true
    · rw [ite_eq_left pass]
      exact ⟨Nat.lt_succ_self _, (testRadix_iff ..).mp pass⟩
    rw [ite_eq_right pass]
    cases e : pickIndex m n seed len with
    | some j =>
      rw [e] at ih
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    | none =>
      rw [e] at ih
      intro j hj
      by_cases last : j = len
      · subst j
        exact fun h => pass ((testRadix_iff ..).mpr h)
      · exact ih j (by omega)

def choose (b m seed n : ℕ) : Option ℕ :=
  (pickIndex m n seed (trials b m)).map (candidate seed)

theorem choose_correct (seed : ℕ) (pos : 0 < n) (size : n ≤ 2^b)
    (rough : Rough (threshold b m) n) :
    ∃ j < trials b m, choose b m seed n = some (candidate seed j) ∧
      Safe m n (candidate seed j) := by
  have cert := pickIndex_spec m n seed (trials b m)
  rw [choose]
  cases e : pickIndex m n seed (trials b m) with
  | none =>
    rw [e] at cert
    obtain ⟨j, hj, good⟩ := exists_safe seed pos size rough
    exact False.elim (cert j hj good)
  | some j =>
    rw [e] at cert
    exact ⟨j, cert.1, rfl, cert.2⟩

end ECDLP.GroupReduction.Signed
