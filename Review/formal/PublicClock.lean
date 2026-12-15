import Review.formal.GroupWire

/- Independent consequence of the raw-list endpoint. Run for the full explicit
   public clock, freeze at a halt, and reject an out-of-bounds move. The
   interpreter receives no exact clock, space witness, or validity proof. -/
namespace ECDLP.PublicClock
set_option autoImplicit false
open ECDLP ECDLP.Wire ECDLP.Post.Ordinal Turing
variable {m n S : ℕ} {A : Table m n}

def frozen (A : Table m n) (s : Snapshot m n S) : Option (Snapshot m n S) :=
  match read A s with
  | none => some s
  | some _ => advance A s

def tick (A : Table m n) (s : Option (Snapshot m n S)) : Option (Snapshot m n S) :=
  s.bind (frozen A)

theorem successful {s z : Snapshot m n S} (h : advance A s = some z) :
    frozen A s = some z := by
  cases e : read A s with
  | none => simp [advance,e] at h
  | some a => simp [frozen,e,h]

theorem follows {x : List (Letter m)} {t : ℕ} {c : Snapshot m n S}
    (run : simulate A x t S = some c) :
    (tick A)^[t] (some (initial n S x)) = some c := by
  induction t generalizing c with
  | zero => exact run
  | succ t ih =>
    unfold simulate at run
    rw [Function.iterate_succ_apply'] at run
    obtain ⟨s,g,e⟩ := Option.bind_eq_some_iff.mp run
    rw [Function.iterate_succ_apply',ih g]
    exact successful e

theorem room {x y : List (Letter m)} {t S' : ℕ}
    (h : Trajectory (machine A) x y t S) (more : S ≤ S') :
    Trajectory (machine A) x y t S' := by
  obtain ⟨u,v,w,c,p,g,j,k,h,z⟩ := h
  refine ⟨by omega,by omega,w,c,p,g,j,k,?_,z⟩
  intro i hi
  obtain ⟨a,b,d⟩ := h i hi
  exact ⟨a,by omega,fun j out => d j (by omega)⟩

theorem full {x y : List (Letter m)} {t N S' : ℕ}
    (h : Trajectory (machine A) x y t S) (more : S ≤ S') (long : t ≤ N) :
    x.length ≤ S'+1 ∧ y.length ≤ S'+1 ∧
      ∃ c : Snapshot m n S', (tick A)^[N] (some (initial n S' x)) = some c ∧
        c.head = 0 ∧ c.tape = display S' y ∧ read A c = none := by
  have h' := room h more
  obtain ⟨c,run,head,tape,halt⟩ := on_array h'
  refine ⟨h'.1,h'.2.1,c,?_,head,tape,halt⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le long
  rw [Nat.add_comm,Function.iterate_add_apply,follows run]
  exact Function.iterate_fixed (by simp [tick,frozen,halt]) k

def fieldLength (r : Record) := (r.p^r.degree).log2 + 1
def limit (C : ℕ) (r : Record) :=
  let b := fieldLength r
  2^(C*((b*(b.log2+1)).sqrt+1))
def lastCell (D : ℕ) (r : Record) := (fieldLength r + 1)^D-1

def publicRun (A : Table m n) (C D : ℕ) (r : Record) :=
  (tick A)^[limit C r] (some (initial n (lastCell D r) (word m (input r))))

theorem rawSolved :
    ∃ (m n : ℕ) (A : Table m n) (C D : ℕ), ∀ (r : Record) (h : r.Valid),
      let _ : Fact r.p.Prime := ⟨h.prime⟩
      let _ : Fact (Irreducible r.modulus) := ⟨h.irreducible⟩
      let P := h.actual r.P h.base
      let Q := h.actual r.Q h.target
      ∃ u v c,
        (0 < u ∧ u • P = 0 ∧ ∀ j : ℕ, 0 < j → j • P = 0 → u ≤ j) ∧
        (v = none ↔ ∀ j : ℕ, j • P ≠ Q) ∧
        (∀ k : ℕ, v = some k ↔ k • P = Q ∧ ∀ j : ℕ, j • P = Q → k ≤ j) ∧
        (word m (input r)).length ≤ lastCell D r + 1 ∧
        (word m (output u v)).length ≤ lastCell D r + 1 ∧
        publicRun A C D r = some c ∧ c.head = 0 ∧
        c.tape = display (lastCell D r) (word m (output u v)) ∧ read A c = none := by
  obtain ⟨m,n,A,C,D,all⟩ := Conclusion.ecdlp_lists
  refine ⟨m,n,A,C,D,?_⟩
  intro r h
  let _ : Fact r.p.Prime := ⟨h.prime⟩
  let _ : Fact (Irreducible r.modulus) := ⟨h.irreducible⟩
  let P := h.actual r.P h.base
  let Q := h.actual r.Q h.target
  obtain ⟨u,v,t,S,pos,_,dvd,no,yes,least,clock,_,space,path,_⟩ := all r h
  have e : S ≤ lastCell D r := by
    change S+1 ≤ (fieldLength r + 1)^D at space
    unfold lastCell
    omega
  obtain ⟨i,o,c,d,head,tape,halt⟩ := full path e (show t ≤ limit C r from clock)
  have absent : v = none ↔ ∀ j : ℕ, j • P ≠ Q := by
    constructor
    · intro none j eq
      exact no.mp none (AddSubgroup.mem_zmultiples_iff.mpr
        ⟨(j:ℤ),(natCast_zsmul P j).trans eq⟩)
    · intro e
      cases ev : v with
      | none => rfl
      | some k => exact (e k ((yes k).mp ev).2).elim
  refine ⟨u,v,c,⟨pos,(dvd u).mp dvd_rfl,fun j p z => Nat.le_of_dvd p ((dvd j).mpr z)⟩,
    absent,?_,i,o,d,head,tape,halt⟩
  intro k
  constructor
  · intro eq
    exact ⟨((yes k).mp eq).2,least k eq⟩
  · rintro ⟨ok,low⟩
    cases ev : v with
    | none => exact (absent.mp ev k ok).elim
    | some j =>
      have s : k = j := Nat.le_antisymm (low j ((yes j).mp ev).2) (least j ev k ok)
      rw [s]

#print axioms rawSolved
end ECDLP.PublicClock
