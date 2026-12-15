import Review.formal.GaussProbe
import Review.formal.GaussStack

/-!
# A bounded stack machine for the exact preorder of the Fourier-word probe
The scanner advances to a sibling only after a miss. A hit unwinds all
the way to the root, adding the chosen coordinate at each return.
-/
namespace ECDLP.Gauss.ProbeStack
open Stack ECDLP.Gauss.Frame
variable {d t u T B : ℕ}

abbrev Query (d : ℕ) := ℕ × Frame (Fin d)
abbrev Path (d : ℕ) := List (Fin d)
abbrev Reply (d : ℕ) := Option (Path d)
abbrev Scan (d : ℕ) := Query d × Path d × Reply d
abbrev Job (d : ℕ) := Query d ⊕ Scan d
abbrev Save (d : ℕ) := Query d × Fin d × Path d

def begin (test : Frame (Fin d) → Bool) (q : Query d) : Action (Job d) (Save d) (Reply d) :=
  if test q.2 then .done (some [])
  else if q.1 = 0 then .done none
  else .jump (.inr ((q.1-1,q.2),List.finRange d,none))

def scan (x : Scan d) : Action (Job d) (Save d) (Reply d) :=
  match x.2.2 with
  | some l => .done (some l)
  | none =>
    match x.2.1 with
    | [] => .done none
    | i::l => .call (.inl (x.1.1,x.1.2.rotate i)) (x.1,i,l)

def program (test : Frame (Fin d) → Bool) : Program (Job d) (Save d) (Reply d) :=
  ⟨Sum.elim (begin test) scan,
   fun k r => .inr (k.1,k.2.2,r.map (List.cons k.2.1))⟩

def request (T B : ℕ) (q : Query d) := q.1 ≤ T ∧ q.2.Bounded B
def short (T : ℕ) (r : Reply d) := ∀ l, r = some l → l.length ≤ T

def guard (d T B : ℕ) : Guard (Job d) (Save d) (Reply d) where
  active := Sum.elim (request T B)
    (fun x => request T B x.1 ∧ x.2.1.length ≤ d ∧ short T x.2.2)
  stored := fun k => request T B k.1 ∧ k.2.2.length ≤ d
  result := short T

variable {test : Frame (Fin d) → Bool} {F : Frame (Fin d)} {l : Path d}

def Costed (test : Frame (Fin d) → Bool) (T B t : ℕ) (F : Frame (Fin d)) :=
  ∃ v, Within (program test) (guard d T B) (.inl (t,F)) (probe test t F).path v t ∧
    v+2 ≤ 4*(probe test t F).probes

theorem scan_costed (b : F.Bounded B) (h : t+1 ≤ T) (r : l.length ≤ d)
    (ih : ∀ i, Costed test T B t (F.rotate i)) :
    let a := children (fun i => probe test t (F.rotate i)) l
    ∃ v, Within (program test) (guard d T B) (.inr ((t,F),l,none)) a.path v (t+1) ∧
      v ≤ 4*a.probes+1 := by
  induction l with
  | nil =>
    refine ⟨1,(Within.done ?_ rfl ?_).up le_rfl (Nat.zero_le _),le_rfl⟩
    · exact ⟨⟨Nat.le_of_succ_le h,b⟩,r,fun j k => by contradiction⟩
    · exact fun _ e => by contradiction
  | cons i l step =>
    rw [List.length_cons] at r
    have q : request T B (t,F) := ⟨Nat.le_of_succ_le h,b⟩
    have a : (guard d T B).active (.inr ((t,F),i::l,none)) :=
      ⟨q,r,fun _ k => by contradiction⟩
    have k : (guard d T B).stored ((t,F),i,l) := ⟨q,Nat.le_of_succ_le r⟩
    obtain ⟨v,c,p⟩ := ih i
    dsimp only
    rw [children]
    cases z : (probe test t (F.rotate i)).path with
    | none =>
      rw [z] at c
      obtain ⟨u,y,j⟩ := step (Nat.le_of_succ_le r)
      refine ⟨v+u+2,(Within.call a (k:=((t,F),i,l)) rfl k c y).up le_rfl ?_,?_⟩
      · exact max_le le_rfl le_rfl
      · dsimp only; omega
    | some w =>
      rw [z] at c
      have sz : short T (some (i::w)) := by
        intro l e
        obtain rfl := Option.some.inj e
        exact (Nat.succ_le_succ (probe_hit z).1).trans h
      have y : Within (program test) (guard d T B)
          (.inr ((t,F),l,some (i::w))) (some (i::w)) 1 0 :=
        Within.done ⟨q,Nat.le_of_succ_le r,sz⟩ rfl sz
      refine ⟨v+1+2,(Within.call a (k:=((t,F),i,l)) rfl k c y).up le_rfl ?_,?_⟩
      · exact max_le le_rfl (Nat.zero_le _)
      · dsimp only; omega

theorem costed (test : Frame (Fin d) → Bool) (b : F.Bounded B) (h : t ≤ T) :
    Costed test T B t F := by
  induction t generalizing F with
  | zero =>
    unfold Costed
    rw [probe]
    refine ⟨1,Within.done ⟨h,b⟩ ?_ ?_,by norm_num⟩
    · simp only [program,Sum.elim_inl,begin]
      split <;> rfl
    · intro l w
      split at w
      · cases w; exact Nat.zero_le _
      · contradiction
  | succ t ih =>
    unfold Costed
    rw [probe]
    split
    · rename_i z
      refine ⟨1,(Within.done (p:=program test) (g:=guard d T B) (a:=Sum.inl (t+1,F)) ⟨h,b⟩ ?_ ?_).up le_rfl (Nat.zero_le _),by norm_num⟩
      · simp [program,begin,z]
      · intro l w; cases w; exact Nat.zero_le _
    · rename_i z
      obtain ⟨v,c,p⟩ := scan_costed (l:=List.finRange d) b h (by simp)
        (fun i => ih (b.rotate i) (Nat.le_of_succ_le h))
      refine ⟨v+1,Within.jump ⟨h,b⟩ ?_ c,?_⟩
      · simp [program,begin,z]
      · dsimp only; omega

theorem within (test : Frame (Fin d) → Bool) (b : F.Bounded B) (t : ℕ) :
    Within (program test) (guard d t B) (.inl (t,F)) (probe test t F).path
      (4*(d+1)^t) t := by
  obtain ⟨v,c,p⟩ := costed test b (le_refl t)
  exact c.up ((Nat.le_add_right _ _).trans (p.trans
    (Nat.mul_le_mul_left _ (probe_cost test t F)))) le_rfl

end ECDLP.Gauss.ProbeStack
