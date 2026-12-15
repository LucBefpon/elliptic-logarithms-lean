import Review.formal.GroupRAMSequence

/-! A typed branch on the first matching entry, implemented by an ordinal scan. -/
namespace ECDLP.RAM
set_option autoImplicit false
open GroupReduction.Signed

namespace Search
variable {T : Type}

def at? (p : T → Bool) (xs : List T) (k : ℕ) : Option ℕ :=
  (xs[k]?).bind fun x => if p x then some k else none

theorem scan_get (p : T → Bool) (xs : List T) (m : ℕ) (hm : m ≤ xs.length) :
    (scan false (at? p xs) m).bind (fun k => xs[k]?) = (xs.take m).find? p := by
  induction m with
  | zero => simp [scan]
  | succ m ih =>
    have u : m < xs.length := hm
    rw [List.take_succ_eq_append_getElem u,List.find?_append,← ih u.le,scan]
    cases z : scan false (at? p xs) m with
    | none =>
      simp only [at?,List.getElem?_eq_getElem u]
      cases hp : p xs[m] <;> simp [prefer,hp,List.getElem?_eq_getElem u]
    | some k =>
      obtain ⟨j,hj,w⟩ := scan_some z
      have t := hj.trans u
      simp only [at?,List.getElem?_eq_getElem t,Option.bind_some] at w
      split at w
      · obtain rfl := Option.some.inj w
        simp [prefer,List.getElem?_eq_getElem t]
      · contradiction

end Search

variable {ι : Type} {e : Env ι} {T : ι → Type} {c : ∀ i, T i → Data}
  {xs : ∀ i, List (T i)} {f : ι → Data}

theorem SeqE.findCase (a : SeqE e c xs) (p : ∀ i, T i → Bool)
    (test : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ x : ∀ j, T (r j), Build d (fun j => c (r j) (x j)) →
      BoolE d (fun j => p (r j) (x j)))
    (no : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      (∀ j, (xs (r j)).find? (p (r j))=none) → Build d (fun j => f (r j)))
    (yes : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ x : ∀ j, T (r j), Build d (fun j => c (r j) (x j)) →
      (∀ j, (xs (r j)).find? (p (r j))=some (x j)) → Build d (fun j => f (r j))) :
    Build e f := by
  let select := fun i => Search.scan false (Search.at? (p i) (xs i)) (xs i).length
  have cover (i : ι) : (xs i).find? (p i)=(select i).bind (fun k => (xs i)[k]?) := by
    rw [show select i=_ from rfl,Search.scan_get _ _ _ le_rfl,List.take_length]
  have h : OptionE e select := by
    refine OptionE.scan false a.length a.count.time (fun i => Search.at? (p i) (xs i)) ?_
    intro κ d r w k hk lt
    have y := test w _ ((a.over w).read hk lt)
    exact (OptionE.ite _ y.asTest (OptionE.present hk) (OptionE.absent d)).change fun j => by
      simp only [Search.at?,List.getElem?_eq_getElem (lt j),Option.bind_some]
  refine h.casesE ?_ ?_
  · let w := Over.restrict e (fun i => select i=none)
    exact no w fun j => by rw [cover,j.property]; rfl
  · intro κ d r w k hk eq
    have u (j : κ) : k j < (xs (r j)).length := by
      obtain ⟨m,hm,v⟩ := Search.scan_some (eq j)
      simp only [Search.at?,List.getElem?_eq_getElem hm,Option.bind_some] at v
      split at v
      · exact Option.some.inj v ▸ hm
      · contradiction
    exact yes w _ ((a.over w).read hk u) fun j => by
      rw [cover,eq j,Option.bind_some,List.getElem?_eq_getElem (u j)]

end ECDLP.RAM
