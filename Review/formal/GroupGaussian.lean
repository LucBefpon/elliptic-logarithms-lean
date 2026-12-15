import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
Column elimination, with a second register for recovering one block of
the solution. Every coordinate is processed once. Eliminating a column
does not increase the length of the active list.
-/
namespace ECDLP.GroupReduction.Trace.Gauss
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

def step (r : A →ₗ[K] K) (p q : A × A) : A × A := q - (r q.1 / r p.1) • p

variable [DecidableEq K]

def pivot (r : A →ₗ[K] K) (V : List (A × A)) :=
  V.find? fun p => decide (r p.1 ≠ 0)

def sweep : List (A →ₗ[K] K) → List (A × A) → A × A → A × A
  | [], _, x => x
  | r::rs, V, x =>
    match pivot r V with
    | none => sweep rs V x
    | some p => sweep rs (V.map (step r p)) (step r p x)

variable {r : A →ₗ[K] K} {V : List (A × A)} {p : A × A}

lemma pivot_found (h : pivot r V = some p) : p ∈ V ∧ r p.1 ≠ 0 :=
  ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some (p:=fun q : A × A => decide (r q.1 ≠ 0)) h)⟩

lemma pivot_none (h : pivot r V = none) : ∀ q ∈ V, r q.1 = 0 := by
  simpa using (List.find?_eq_none.mp h)

omit [DecidableEq K] in
lemma step_zero (r : A →ₗ[K] K) (p q : A × A) (nz : r p.1 ≠ 0) :
    r (step r p q).1 = 0 := by
  simp [step, div_mul_cancel₀ _ nz]

variable {M : Type*} [AddCommGroup M] [Module K M]

lemma preserve (obs : A × A →ₗ[K] M) (rs : List (A →ₗ[K] K)) (x : A × A)
    (h : ∀ p ∈ V, obs p = 0) : obs (sweep rs V x) = obs x := by
  induction rs generalizing V x with
  | nil => rfl
  | cons r rs ih =>
    rw [sweep]
    split
    · exact ih x h
    · rename_i p found
      have zero := h p (pivot_found found).1
      have e (q : A × A) : obs (step r p q) = obs q := by simp [step, zero]
      rw [ih, e]
      intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      rw [e, h q hq]

def generated (K : Type*) [Field K] [Module K A] (V : List (A × A)) : Submodule K A :=
  Submodule.span K {x | ∃ q ∈ V, q.1 = x}

omit [DecidableEq K] in
lemma first_mem {q : A × A} (hq : q ∈ V) : q.1 ∈ generated K V :=
  Submodule.subset_span (s:={x | ∃ p ∈ V, p.1 = x}) ⟨q,hq,rfl⟩

omit [DecidableEq K] in
lemma step_mem (r : A →ₗ[K] K) (p x : A × A) (h : x.1 ∈ generated K V) :
    (step r p x).1 ∈ generated K (V.map (step r p)) := by
  let proj : A →ₗ[K] A :=
    { toFun := fun a => a - (r a / r p.1) • p.1
      map_add' := by
        intro a b
        rw [map_add, add_div, add_smul]
        abel
      map_smul' := by
        intro a u
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, ← mul_smul,
          mul_div_assoc] }
  have le : generated K V ≤ (generated K (V.map (step r p))).comap proj := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨q,hq,rfl⟩ := hy
    exact first_mem (List.mem_map.mpr ⟨q,hq,rfl⟩)
  exact le h

lemma sweep_row (rs : List (A →ₗ[K] K)) (x : A × A)
    (h : ∀ q ∈ V, r q.1 = 0) : r (sweep rs V x).1 = r x.1 :=
  preserve (r.comp (LinearMap.fst K A A)) rs x h

lemma complete (rs : List (A →ₗ[K] K)) (x : A × A) (h : x.1 ∈ generated K V) :
    ∀ r ∈ rs, r (sweep rs V x).1 = 0 := by
  induction rs generalizing V x with
  | nil => simp
  | cons r rs ih =>
    rw [sweep]
    split
    · rename_i no
      have cols := pivot_none no
      have le : generated K V ≤ LinearMap.ker r := by
        apply Submodule.span_le.mpr
        rintro _ ⟨q,hq,rfl⟩
        exact cols q hq
      intro a ha
      rcases List.mem_cons.mp ha with e|e
      · subst a
        rw [sweep_row _ _ cols]
        exact le h
      · exact ih x h _ e
    · rename_i p found
      have zero := step_zero r p
      have nz := (pivot_found found).2
      have cols : ∀ q ∈ V.map (step r p), r q.1 = 0 := by
        intro q hq
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hq
        exact zero z nz
      intro a ha
      rcases List.mem_cons.mp ha with e|e
      · subst a
        rw [sweep_row _ _ cols]
        exact zero x nz
      · exact ih _ (step_mem _ _ x h) _ e

end ECDLP.GroupReduction.Trace.Gauss
