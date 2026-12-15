import Std

/-!
Adaptive prefix search with a possibly cancelling additive marker.

Only the first hit must be isolated. Later prefix sums can be arbitrary, and
the scale may even depend on the prefix. The decision program records its
full adaptive query structure. A continuation is selected only after a bit
has been returned. `Budget` bounds every path, including impossible answers.
-/

namespace ECDLP.Prefix

inductive Program where
  | done (result : Option Nat)
  | ask (length : Nat) (more : Bool → Program)

def Program.run (q : Nat → Bool) : Program → Option Nat
  | .done out => out
  | .ask t k => (k (q t)).run q

def Program.Budget (cap : Nat) : Nat → Program → Prop
  | _, .done none => True
  | _, .done (some r) => r < cap
  | 0, .ask _ _ => False
  | fuel+1, .ask t k => t ≤ cap ∧ ∀ a, (k a).Budget cap fuel

def split : Nat → Nat → Program
  | 0, lo => .done (some lo)
  | j+1, lo =>
      .ask (lo+2^j) (fun b => split j (if b then lo else lo+2^j))

/-- Test length 2^j before doubling. The cap is 2^(j+fuel). -/
def grow : Nat → Nat → Program
  | 0, j => .ask (2^j) (fun b => if b then split j 0 else .done none)
  | f+1, j => .ask (2^j) (fun b => if b then split j 0 else grow f (j+1))

def search (bits : Nat) := grow bits 0

theorem split_budget {j lo cap fuel : Nat} (bound : lo + 2^j ≤ cap) (enough : j ≤ fuel) :
    (split j lo).Budget cap fuel := by
  induction j generalizing lo fuel with
  | zero =>
    simp only [Nat.pow_zero] at bound
    rw [split, Program.Budget]
    exact bound
  | succ j ih =>
    rw [Nat.pow_succ] at bound
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [split, Program.Budget]
      refine ⟨by omega, fun b => ih (by cases b <;> simp <;> omega) (by omega)⟩

theorem grow_budget (fuel j : Nat) :
    (grow fuel j).Budget (2^(j+fuel)) (j+2*fuel+1) := by
  induction fuel generalizing j with
  | zero =>
    rw [grow, Program.Budget]
    refine ⟨Nat.le_refl _, ?_⟩
    intro b
    cases b
    · simp [Program.Budget]
    · exact split_budget (by simp) (by omega)
  | succ f ih =>
    rw [grow, Program.Budget]
    have le : 2^j ≤ 2^(j+(f+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨le, ?_⟩
    intro b
    cases b
    · rw [ite_eq_right (by decide),show j+(f+1)=j+1+f by omega,
        show j+2*(f+1)=j+1+2*f+1 by omega]
      exact ih _
    · exact split_budget (by simpa using le) (by omega)

theorem query_bound (bits : Nat) : (search bits).Budget (2^bits) (2*bits+1) := by
  simpa [search] using grow_budget bits 0

variable {q : Nat → Bool} {k : Nat}

/-- There is no global monotonicity requirement. -/
def LocalStep (q : Nat → Bool) (k : Nat) : Prop :=
  ∀ t ≤ 2*k+1, q t = true ↔ k < t

private theorem bisect_correct (h : LocalStep q k) (j lo : Nat)
    (left : lo ≤ k) (right : k < lo+2^j) (safe : lo+2^j ≤ 2*k+1) :
    (split j lo).run q = some k := by
  induction j generalizing lo with
  | zero =>
    rw [Nat.pow_zero] at right
    rw [split, Program.run, show lo=k by omega]
  | succ j ih =>
    rw [Nat.pow_succ] at right safe
    rw [split, Program.run]
    by_cases e : k < lo+2^j
    · rw [ite_eq_left ((h _ (by omega)).mpr e)]
      exact ih lo left e (by omega)
    · rw [ite_eq_right (fun u => e ((h _ (by omega)).mp u))]
      exact ih _ (by omega) (by omega) (by omega)

theorem grow_correct (h : LocalStep q k) {fuel j : Nat}
    (safe : 2^j ≤ 2*k+1) (room : k < 2^(j+fuel)) :
    (grow fuel j).run q = some k := by
  induction fuel generalizing j with
  | zero =>
    rw [Nat.add_zero] at room
    rw [grow, Program.run, ite_eq_left ((h _ safe).mpr room)]
    exact bisect_correct h j 0 (by omega) (by omega) (by omega)
  | succ f ih =>
    rw [grow, Program.run]
    by_cases e : k < 2^j
    · rw [ite_eq_left ((h _ safe).mpr e)]
      exact bisect_correct h j 0 (by omega) (by omega) (by omega)
    · rw [ite_eq_right (fun u => e ((h _ safe).mp u))]
      exact ih (by rw [Nat.pow_succ]; omega) (by rw [show j+1+f=j+(f+1) by omega]; exact room)

theorem found (h : LocalStep q k) {bits : Nat} (lt : k < 2^bits) :
    (search bits).run q = some k := by
  exact grow_correct h (by simp) (by simpa)

private theorem all_zero (fuel j : Nat) (z : ∀ t ≤ 2^(j+fuel), q t=false) :
    (grow fuel j).run q = none := by
  induction fuel generalizing j with
  | zero => rw [Nat.add_zero] at z; rw [grow, Program.run, z _ (Nat.le_refl _)]; rfl
  | succ f ih =>
    have le : 2^j ≤ 2^(j+(f+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [grow, Program.run, z _ le, ite_eq_right (by decide)]
    exact ih _ (by rw [show j+1+f=j+(f+1) by omega]; exact z)

theorem absent {bits : Nat} (h : ∀ t ≤ 2^bits, q t=false) :
    (search bits).run q = none := all_zero _ _ (by simpa)

section Sum
variable {F : Type} [Zero F] [Add F] [DecidableEq F]
    [Std.LawfulLeftIdentity (fun x y : F => x+y) 0]
    [Std.LawfulRightIdentity (fun x y : F => x+y) 0]

def measure (f : Nat → Nat → F) (t : Nat) : Bool :=
  decide (((List.range t).map (f t)).sum ≠ 0)

omit [DecidableEq F] in
theorem only_one (f : Nat → F) (k t : Nat) (off : ∀ r < t, r≠k → f r=0) :
    ((List.range t).map f).sum = if k<t then f k else 0 := by
  have aux (l : List Nat) (nd : l.Nodup) (ok : ∀ r ∈ l, r≠k → f r=0) :
      (l.map f).sum = if k∈l then f k else 0 := by
    induction l with
    | nil => simp
    | cons r l ih =>
      obtain ⟨miss, tail⟩ := List.nodup_cons.mp nd
      rw [List.map_cons, List.sum_cons, ih tail (fun s hs => ok s (by simp [hs]))]
      by_cases e : r=k
      · subst r
        simp [miss, Std.LawfulRightIdentity.right_id]
      · simp [ok r (by simp) e, Ne.symm e, Std.LawfulLeftIdentity.left_id]
  simpa using aux _ (List.nodup_range (n:=t)) (fun r hr => off r (List.mem_range.mp hr))

theorem local_of_support {f : Nat → Nat → F}
    (s : ∀ t ≤ 2*k+1, ∀ r < t, f t r ≠ 0 ↔ r=k) :
    LocalStep (measure f) k := by
  intro t ht
  rw [measure, decide_eq_true_eq, only_one _ k _ (fun r hr ne => by
    by_cases z : f t r = 0
    · exact z
    · exact False.elim (ne ((s t ht r hr).mp z)))]
  by_cases h : k<t
  · rw [ite_eq_left h]
    exact iff_of_true ((s _ ht _ h).mpr rfl) h
  · rw [ite_eq_right h]
    exact iff_of_false (fun bad => bad rfl) h

theorem empty {f : Nat → Nat → F} {bits : Nat}
    (s : ∀ t ≤ 2^bits, ∀ r < t, f t r=0) :
    (search bits).run (measure f) = none := by
  apply absent
  intro t ht
  rw [measure, only_one _ t _ (fun r hr _ => s _ ht _ hr), ite_eq_right (Nat.lt_irrefl _)]
  simp
end Sum

/-- Any arithmetic progression with first term k and period strictly above k
has just one term on [0,2*k+1). No knowledge of the period enters search. -/
theorem progression {n k r : Nat} (small : k<n) (early : r≤2*k) :
    (∃ j, r=k+j*n) ↔ r=k := by
  constructor
  · rintro ⟨j, hj⟩
    cases j with
    | zero => simpa using hj
    | succ j => rw [Nat.succ_mul] at hj; omega
  · intro e
    exact ⟨0, by simpa⟩

end ECDLP.Prefix
