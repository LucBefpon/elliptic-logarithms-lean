import Review.formal.GroupGuarded

/-!
Worst-case accounting for the adaptive prefix controller, including
adversarial replies on unsupported inputs. These are bounds on the number
of calls and the sum and peak of costs assigned to the callback. They do
not price a transition of the callback in bit operations.
-/
namespace ECDLP.GroupReduction.Signed.Guarded

open ECDLP.Prefix

/-- A finite-width callback with an explicit iteration limit. Commands
either return a bit or give the next work-register contents. The input
and its immutable parameters are implicit in the chosen transition. -/
structure Machine (width : ℕ) where
  start : Fin (2^width)
  step : Fin (2^width) → Bool ⊕ Fin (2^width)

namespace Machine
variable {width : ℕ} (m : Machine width)

/-- Exhausted fuel returns a fixed bit even on out-of-promise inputs. -/
def run : ℕ → Fin (2^width) → Bool
  | 0, _ => false
  | t+1, state =>
    match m.step state with
    | .inl bit => bit
    | .inr next => run t next

/-- Proof-side count of executed transitions. -/
def steps : ℕ → Fin (2^width) → ℕ
  | 0, _ => 0
  | t+1, state =>
    match m.step state with
    | .inl _ => 1
    | .inr next => steps t next + 1

theorem steps_le (t : ℕ) (state : Fin (2^width)) : m.steps t state ≤ t := by
  induction t generalizing state with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [steps]
    split
    · omega
    · exact Nat.succ_le_succ (ih _)

end Machine

/-- The trace is a mathematical record, never needed as working memory. -/
def trace (cap : ℕ) (q : ℕ → Bool) : Program → List ℕ
  | .done _ => []
  | .ask t next => min t cap :: trace cap q (next (q (min t cap)))

def elapsed (cost : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => cost i + elapsed cost is

def peak (space : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => max (space i) (peak space is)

variable {cap bits T S : ℕ}

theorem every_path {limit fuel : ℕ} {prog : Program} (h : prog.Budget limit fuel)
    (cap : ℕ) (q : ℕ → Bool) :
    let path := trace cap q prog
    path.length ≤ fuel ∧ (∀ i ∈ path, i ≤ cap) ∧
    (∀ k, prog.run (fun t => q (min t cap)) = some k → k < limit) := by
  induction prog generalizing fuel with
  | done out =>
    cases out with
    | none => simp [trace, Program.run]
    | some r => simpa [trace, Program.run, Program.Budget] using h
  | ask t next ih =>
    cases fuel with
    | zero => exact False.elim h
    | succ fuel =>
      obtain ⟨_, more⟩ := h
      obtain ⟨count, bounded, returned⟩ := ih (q (min t cap)) (more _)
      simp only [trace, List.length_cons, List.mem_cons, Program.run]
      refine ⟨Nat.succ_le_succ count, ?_, returned⟩
      intro i hi
      rcases hi with rfl|hi
      · exact min_le_right _ _
      · exact bounded i hi

lemma charges {cost space : ℕ → ℕ} (bound : ∀ i ≤ cap, cost i ≤ T ∧ space i ≤ S)
    {path : List ℕ} (ok : ∀ i ∈ path, i ≤ cap) :
    elapsed cost path ≤ path.length*T ∧ peak space path ≤ S := by
  induction path with
  | nil => simp [elapsed, peak]
  | cons i path ih =>
    obtain ⟨time, mem⟩ := bound i (ok _ (by simp))
    obtain ⟨rest, live⟩ := ih (fun x hx => ok x (by simp [hx]))
    rw [elapsed, peak, List.length_cons, Nat.succ_mul, Nat.add_comm (path.length*T)]
    exact ⟨Nat.add_le_add time rest, max_le mem live⟩

/-- Uniform for every reply sequence, even if the target is not a
multiple of the base, or the fallback is taken at every query. -/
theorem search_budget (bits cap : ℕ) (q : ℕ → Bool) {cost space : ℕ → ℕ}
    (bound : ∀ i ≤ cap, cost i ≤ T ∧ space i ≤ S) :
    let path := trace cap q (search bits)
    path.length ≤ 2*bits+1 ∧ (∀ i ∈ path, i ≤ cap) ∧
    elapsed cost path ≤ (2*bits+1)*T ∧ peak space path ≤ S ∧
    (∀ k, cappedSearch bits cap q = some k → k < 2^bits) := by
  obtain ⟨count, bounded, returned⟩ := every_path (query_bound bits) cap q
  obtain ⟨time, mem⟩ := charges bound bounded
  exact ⟨count, bounded, time.trans (Nat.mul_le_mul_right T count), mem, returned⟩

/-- A pair of searches consumes only a sum of times and a maximum of
callback state widths. The second search may be skipped. -/
theorem both_budgets (bits cap T S : ℕ) (ord log : ℕ → Machine S) :
    let answer := fun (m : ℕ → Machine S) i => (m i).run T (m i).start
    let cost := fun (m : ℕ → Machine S) i => (m i).steps T (m i).start
    let calls := fun m => trace cap (answer m) (search bits)
    (calls ord).length + (calls log).length ≤ 4*bits+2 ∧
    elapsed (cost ord) (calls ord) + elapsed (cost log) (calls log) ≤ (4*bits+2)*T ∧
    max (peak (fun _ => S) (calls ord)) (peak (fun _ => S) (calls log)) ≤ S := by
  intro answer cost calls
  have each (m : ℕ → Machine S) := search_budget bits cap (answer m)
    (cost := cost m) (space := fun _ => S) (T := T) (S := S)
    (fun i _ => ⟨(m i).steps_le T _, Nat.le_refl _⟩)
  obtain ⟨ho, _, to', so, _⟩ := each ord
  obtain ⟨hl, _, tl, sl, _⟩ := each log
  refine ⟨?_, ?_, max_le so sl⟩
  · exact (Nat.add_le_add ho hl).trans (by omega)
  · apply (Nat.add_le_add to' tl).trans
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

end ECDLP.GroupReduction.Signed.Guarded
