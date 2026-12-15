import Review.formal.GroupRAMMiller

/-!
The addresses of the small-prime subproblems. A scan which finds no
divisor leaves the address unchanged. Thereafter every call represents
the same residual problem even if its unspent fuel differs.
-/
namespace ECDLP.RAM.Peel
set_option autoImplicit false
open GroupReduction GroupReduction.Signed Parameters

structure Frame (G : Type) where
  n : ℕ
  P : G
  Q : G

variable {G : Type} [AddCommGroup G]
    {T b p k j : ℕ} {x : Frame G}

def selected (T n : ℕ) := (smallDivisor n T).getD 0

theorem selected_le (T n : ℕ) : selected T n ≤ T := by
  have h := smallDivisor_spec n T
  unfold selected
  cases e : smallDivisor n T with
  | none => exact Nat.zero_le _
  | some l =>
    rw [e] at h
    exact h.2.2

def step (T k : ℕ) (x : Frame G) : Frame G :=
  let l := selected T x.n
  let q := strip l k x.n
  if smallDivisor x.n T=none then x else ⟨q.2,l^q.1 • x.P,l^q.1 • x.Q⟩

def walk (T b : ℕ) (x : Frame G) : ℕ → Frame G
  | 0 => x
  | j+1 => step T (b-j) (walk T b x j)

structure Valid (p b T k : ℕ) (x : Frame G) : Prop where
  pos : 0<x.n
  size : x.n ≤ 2^b
  away : ¬p ∣ x.n
  down : x.n ≤ 2^k ∨ smallDivisor x.n T=none

theorem Valid.step (v : Valid p b T (k+1) x) : Valid p b T k (Peel.step T (k+1) x) := by
  have h := smallDivisor_spec x.n T
  dsimp only [Peel.step,selected]
  cases e : smallDivisor x.n T with
  | none =>
    rw [ite_eq_left rfl]
    exact ⟨v.pos,v.size,v.away,Or.inr e⟩
  | some l =>
    rw [e] at h
    obtain ⟨prime,dv,_⟩ := h
    have size := v.down.resolve_right (fun z => by rw [e] at z; contradiction)
    obtain ⟨_,eq,pos,_⟩ := strip_spec prime v.pos size
    have dr : (strip l (k+1) x.n).2 ∣ x.n := ⟨_,eq.trans (Nat.mul_comm _ _)⟩
    exact ⟨pos,(Nat.le_of_dvd v.pos dr).trans v.size,
      fun u => v.away (dvd_trans u dr),Or.inl (strip_decreases prime dv v.pos size)⟩

theorem Valid.index (v : Valid p b T b x) (le : j≤b) :
    Valid p b T (b-j) (walk T b x j) := by
  induction j with
  | zero => exact v
  | succ j ih =>
    have old := ih (by omega)
    rw [walk,show b-j=b-(j+1)+1 by omega]
    rw [show b-j=b-(j+1)+1 by omega] at old
    exact old.step

omit [AddCommGroup G] in
theorem Valid.last (v : Valid p b T 0 x) : Rough T x.n := by
  rcases v.down with short|none
  · rw [pow_zero] at short
    have pos := v.pos
    have eq : x.n=1 := by omega
    intro l prime dv
    rw [eq,Nat.dvd_one] at dv
    exact (prime.ne_one dv).elim
  · have h := smallDivisor_spec x.n T
    rw [none] at h
    exact h

variable [DecidableEq G]

def localAnswer (T k : ℕ) (x : Frame G) :=
  let l := selected T x.n
  let q := strip l k x.n
  primePower l q.1 (fun U V => scan U V l) (q.2 • x.P) (q.2 • x.Q)

def answer (T : ℕ) (R : ℕ → G → G → Answer) (k : ℕ) (x : Frame G) :=
  peelSmall T R k x.n x.P x.Q

theorem idle (R : ℕ → G → G → Answer) (k : ℕ) (none : smallDivisor x.n T=Option.none) :
    answer T R k x=R x.n x.P x.Q := by
  cases k with
  | zero => rfl
  | succ k => simp only [answer,peelSmall,none]

theorem descend (T : ℕ) (R : ℕ → G → G → Answer) (k : ℕ) (x : Frame G) :
    let tail := answer T R k (step T (k+1) x)
    (if smallDivisor x.n T=none then tail else merge (localAnswer T (k+1) x) tail) =
      answer T R (k+1) x := by
  cases e : smallDivisor x.n T with
  | none =>
    simp only [step,e,ite_true]
    rw [idle R k e,idle R (k+1) e]
  | some l =>
    dsimp only
    conv_rhs => rw [answer,peelSmall,e]
    simp only [step,localAnswer,selected,e,reduceCtorEq,ite_false,Option.getD_some]
    rfl

theorem rough_of_none {n T : ℕ} (h : smallDivisor n T=none) : Rough T n := by
  have v := smallDivisor_spec n T
  rw [h] at v
  exact v

theorem valid_size (A : Backend G)
    (v : Valid p b (threshold b (horizon b)) k x) :
    Work.Short (2^(b+b))
      (answer (threshold b (horizon b)) (Guarded.residual b A) k x) := by
  rcases v.down with low|none
  · refine (Work.peel_short (j:=2^b) v.pos low x.P x.Q ?_).weaken ?_
    · intro r dv pos rough U V
      exact Work.residual_short pos ((Nat.le_of_dvd v.pos dv).trans v.size) rough A U V
    · rw [pow_add]
      exact Nat.mul_le_mul_right _ v.size
  · rw [idle _ _ none]
    have h := rough_of_none none
    exact (Work.residual_short v.pos v.size h A x.P x.Q).weaken
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))

end ECDLP.RAM.Peel

