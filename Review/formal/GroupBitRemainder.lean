import Review.formal.GroupBitOps

/-!
Euclidean remainders with the dividend already in a register.
Each round moves its high bit to the low end of the partial remainder.
The branch for divisor zero implements x % 0 = x.
-/
namespace ECDLP.GroupReduction.BitMachine.Euclidean
set_option autoImplicit false

variable {x y w j m : ℕ} {s : File w}

def oneBit : Code :=
  [double .a .a (.bit false), double .c .c .saved, minus .t .c .b, choose .c .c .t]

def commit : Code :=
  [⟨.any,.bit false,.b,.b,.b⟩, choose .a .b .c, choose .b .c .b, ⟨.clear,.saved,.c,.c,.c⟩]

def tape : Body := fun d => if d.1 then commit else oneBit

theorem short : Short tape := by
  intro d
  unfold tape
  split <;> exact show 4 ≤ 10 by decide

def high (s : File w) := (Gate.shift.run false (s.reg .a) (s.reg .a)).flag

theorem one_register (s : File w) :
    let f := code oneBit s
    let u := shifted (s.reg .c) (high s)
    let d := diff u (s.reg .b)
    f.reg .a = shifted (s.reg .a) false ∧ f.reg .b=s.reg .b ∧
      f.reg .c = if d.flag then u else d.word := by
  let u := shifted (s.reg .c) (high s)
  let d := diff u (s.reg .b)
  have eq : (code oneBit s).reg .c = (Gate.select.run d.flag u d.word).word := rfl
  rw [Gate.select_exact] at eq
  exact ⟨rfl,rfl,eq⟩

theorem commit_register (s : File w) :
    let f := code commit s
    f.reg .a = (if (s.reg .b).read ≠ 0 then s.reg .b else s.reg .c) ∧
    f.reg .b = (if (s.reg .b).read ≠ 0 then s.reg .c else s.reg .b) ∧
    f.reg .c = Tape.fill false w := by
  let r := Gate.any.run false (s.reg .b) (s.reg .b)
  let p := Gate.select.run r.flag r.word (s.reg .c)
  let q := Gate.select.run p.flag (s.reg .c) r.word
  have e : (code commit s).reg .a=p.word ∧ (code commit s).reg .b=q.word ∧
      (code commit s).reg .c=(Gate.clear.run q.flag (s.reg .c) (s.reg .c)).word :=
    ⟨rfl,rfl,rfl⟩
  simp only [q,p,r,Gate.any_exact,Gate.select_exact,Gate.clear_exact,
    Bool.or_false,decide_eq_true_eq] at e
  exact e

lemma next_mod (m y : ℕ) (b : Bool) :
    let u := 2*(m%y)+b.toNat
    (if u<y then u else u-y) = (2*m+b.toNat)%y := by
  by_cases zero : y=0
  · simp [zero]
  have step : (2*m+b.toNat)%y = (2*(m%y)+b.toNat)%y := by
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod (2*(m%y)),Nat.mul_mod 2 (m%y),Nat.mod_mod]
  rw [step]
  have small := Nat.mod_lt m (Nat.pos_of_ne_zero zero)
  have bit : b.toNat ≤ 1 := by cases b <;> decide
  dsimp only
  split
  · exact (Nat.mod_eq_of_lt ‹_›).symm
  · rw [Nat.mod_eq_sub_mod (show y ≤ 2*(m%y)+b.toNat by omega),
      Nat.mod_eq_of_lt (show 2*(m%y)+b.toNat-y < y by omega)]

structure Invariant (x y j m : ℕ) (s : File w) : Prop where
  decomposition : 2^j*x = 2^w*m + (s.reg .a).read
  divisor : (s.reg .b).read=y
  remainder : (s.reg .c).read=m%y

lemma Invariant.bound (h : Invariant x y j m s) (count : j≤w) : m ≤ x := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos w)
  apply le_trans _ (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) count))
  rw [h.decomposition]
  exact Nat.le_add_right _ _

lemma Invariant.update (h : Invariant x y j m s) (count : j≤w)
    (room : 2*x+1 < 2^w) :
    Invariant x y (j+1) (2*m+(high s).toNat) (code oneBit s) := by
  obtain ⟨ra,rb,rc⟩ := one_register s
  have carry := Gate.shift_total false (s.reg .a) (s.reg .a)
  change (shifted (s.reg .a) false).read + 2^w*(high s).toNat = 2*(s.reg .a).read at carry
  have bit : (high s).toNat ≤ 1 := by cases high s <;> decide
  have bound := (Nat.mod_le m y).trans (h.bound count)
  have step := shifted_read (s.reg .c) (high s) (by rw [h.remainder];omega)
  constructor
  · rw [ra,Nat.pow_succ',Nat.mul_assoc,h.decomposition,Nat.mul_add (2^w),
      Nat.mul_left_comm (2^w) 2 m]
    omega
  · exact (congrArg Word.read rb).trans h.divisor
  · rw [rc,diff_borrow,step,h.divisor,h.remainder,← next_mod]
    simp only [decide_eq_true_eq]
    split
    · exact step.trans (by rw [h.remainder])
    · rw [diff_read _ _ (by rw [step,h.divisor,h.remainder];omega),step,h.remainder,h.divisor]

def advance (s : File w) : ℕ → File w
  | 0 => s
  | j+1 => code oneBit (advance s j)

lemma advance_spec (s : File w) (room : 2*(s.reg .a).read+1 < 2^w)
    (empty : (s.reg .c).read=0) (count : j ≤ w) :
    ∃ m, Invariant (s.reg .a).read (s.reg .b).read j m (advance s j) := by
  induction j with
  | zero => exact ⟨0,by constructor <;> simp [advance,empty]⟩
  | succ j ih =>
    obtain ⟨m,h⟩ := ih (by omega)
    exact ⟨_,h.update (by omega) room⟩

lemma finished (h : Invariant x y w m s) :
    m=x ∧ (s.reg .a).read=0 ∧ (s.reg .b).read=y ∧ (s.reg .c).read=x%y := by
  have dl := h.decomposition
  have lo := h.bound le_rfl
  have eq : m=x := by
    by_contra! e
    have d := Nat.mul_le_mul_left (2^w) (show m+1≤x by omega)
    rw [Nat.mul_succ] at d
    have := Word.read_lt (s.reg .a)
    omega
  subst m
  exact ⟨rfl,by omega,h.divisor,h.remainder⟩

end ECDLP.GroupReduction.BitMachine.Euclidean

