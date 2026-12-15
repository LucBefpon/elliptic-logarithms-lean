import Review.formal.GroupBitGCD

/-!
Equality by zero detection on a modular difference, logarithm by a
prefix counter, and division compatible with total natural division
including a zero divisor. All selectors are input-independent programs.
-/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false
open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion

variable {x y k d w a b : ℕ} {s : File w}

def isEqual : Body := fun _ =>
  [minus .t .a .b, ⟨.any,.bit false,.t,.t,.t⟩, ⟨.copy,.flipped,.t,.t,.t⟩]

theorem isEqual_bound (h : x < 2^w) (g : y < 2^w) :
    Runs isEqual (load w x y 0) (unit (false,false)) (tick w) (cells w)
      (signals (decide (x=y))) := by
  refine one (fun _ => show 3 ≤ 10 by decide) ?_
  let a := Word.digits w x
  let b := Word.digits w y
  let q := (diff a b).word
  let t := Gate.any.run false q q
  have av : a.read=x := Word.read_digits h
  have bv : b.read=y := Word.read_digits g
  have zero : q.read=0 ↔ x=y := by
    have e := Gate.sub_total false a b
    rw [av,bv,Bool.toNat_false] at e
    have qb := Word.read_lt (Gate.sub.run false a b).word
    unfold q diff
    cases hb : (Gate.sub.run false a b).flag <;> simp [hb] at e <;> omega
  change (Gate.copy.run (!t.flag) t.word t.word).flag=decide (x=y)
  simp [t,Gate.copy_exact,Gate.any_exact,zero]

def logarithm : Body := fun d =>
  [⟨.any,.bit false,.a,.a,.a⟩, ⟨.add,.saved,.b,.b,.c⟩, double .a .a (.bit d.1)]

theorem logarithm_short : Short logarithm := fun _ => show 3 ≤ 10 by decide

theorem logarithm_register (s : File w) (v : Digit) :
    let f := code (logarithm v) s
    f.reg .a = shifted (s.reg .a) v.1 ∧
      f.reg .b=(Gate.add.run (decide ((s.reg .a).read≠0)) (s.reg .b) (s.reg .c)).word ∧
      f.reg .c=s.reg .c := by
  let q := Gate.any.run false (s.reg .a) (s.reg .a)
  have r : (code (logarithm v) s).reg .a = shifted q.word v.1 ∧
      (code (logarithm v) s).reg .b=(Gate.add.run q.flag (s.reg .b) (s.reg .c)).word ∧
      (code (logarithm v) s).reg .c=s.reg .c := ⟨rfl,rfl,rfl⟩
  simp only [q,Gate.any_exact,Bool.or_false] at r
  exact r

theorem log_successor (x : ℕ) :
    (x/2).log2 + (decide (x/2≠0)).toNat = x.log2 := by
  rw [Nat.log2_def x]
  by_cases p : 2 ≤ x
  · rw [ite_eq_left p,decide_eq_true (show x/2≠0 by omega)]; rfl
  · simp [p,show x/2=0 by omega]

theorem log_scan (cap : x<2^w) (input : x<2^k) :
    let f := drive logarithm (load w 0 0 0) (binary k x)
    (f.reg .a).read=x ∧ (f.reg .b).read=x.log2 ∧ (f.reg .c).read=0 := by
  induction k generalizing x with
  | zero =>
    have eq : x=0 := by omega
    subst x
    rw [Nat.log2_zero]
    exact ⟨Word.read_digits cap,Word.read_digits cap,Word.read_digits cap⟩
  | succ k ih =>
    rw [pow_succ] at input
    let a := drive logarithm (load w 0 0 0) (binary k (x/2))
    have old : (a.reg .a).read=x/2 ∧ (a.reg .b).read=(x/2).log2 ∧ (a.reg .c).read=0 :=
      ih (by omega) (by omega)
    obtain ⟨ra,rb,rc⟩ := logarithm_register a (Word.low x,false)
    change let f := code (logarithm (Word.low x,false)) a
           (f.reg .a).read=x ∧ (f.reg .b).read=x.log2 ∧ (f.reg .c).read=0
    refine ⟨?_,?_,(congrArg Word.read rc).trans old.2.2⟩
    · rw [ra,shifted_read _ _ (by rw [old.1,Word.low_val]; omega),old.1,Word.low_val]
      omega
    · rw [rb]
      have v : (a.reg .b).read+(a.reg .c).read+
          (decide ((a.reg .a).read≠0)).toNat = x.log2 := by
        rw [old.1,old.2.1,old.2.2,Nat.add_zero,log_successor]
      exact (Gate.add_exact _ _ _ (v.trans_lt ((Nat.log2_le_self x).trans_lt cap))).1.trans v

theorem log_bound (h : Fits x k) :
    Runs logarithm (load (bank k) 0 0 0) (binary (k+1) x)
      (2*Binary.scanCap k) (scratch k) (fun s => (s.reg .b).read=x.log2) := by
  apply static logarithm_short
  exact (log_scan (bank_room (h.up (by omega))) (Binary.high h)).2.1

def protect : Code :=
  [⟨.any,.bit false,.c,.c,.c⟩, ⟨.clear,.saved,.d,.a,.a⟩, choose .a .a .d]
def safeDivision : Body := fun v => divide v ++ protect

theorem safe_short : Short safeDivision := fun _ => show 7 ≤ 10 by decide

theorem protect_register (s : File w) :
    let f := code protect s
    f.reg .a=(if (s.reg .c).read≠0 then s.reg .a else Tape.fill false w) ∧
      f.reg .b=s.reg .b ∧ f.reg .c=s.reg .c := by
  let r := Gate.any.run false (s.reg .c) (s.reg .c)
  let z := Gate.clear.run r.flag (s.reg .a) (s.reg .a)
  let t := Gate.select.run z.flag (s.reg .a) z.word
  have h : (code protect s).reg .a=t.word ∧ (code protect s).reg .b=s.reg .b ∧
      (code protect s).reg .c=r.word := ⟨rfl,rfl,rfl⟩
  simp only [t,z,r,Gate.any_exact,Gate.clear_exact,Gate.select_exact,
    Bool.or_false,decide_eq_true_eq] at h
  exact h

theorem safe_round (ha : (s.reg .a).read=x/2/d) (hb : (s.reg .b).read=x/2%d)
    (hc : (s.reg .c).read=d) (cap : x<2^w) (space : 1<2^w) :
    let f := code (safeDivision (Word.low x,false)) s
    ((f.reg .a).read,(f.reg .b).read) = (x/d,x%d) ∧ (f.reg .c).read=d := by
  let u := 2*(x/2%d)+x%2
  let z := code (divide (Word.low x,false)) s
  have room : u < 2^w := by unfold u; have := Nat.mod_le (x/2) d; omega
  have go := divide_round (x:=x) ha hb hc room
  have size : (if d ≤ u then (2*(x/2/d)+1,u-d) else (2*(x/2/d),u)).1 < 2^w := by
    by_cases p : d=0
    · simp [p,space]
    · have e := Binary.divide_step x d (Nat.pos_of_ne_zero p)
      unfold u
      rw [e]
      exact (Nat.div_le_self ..).trans_lt cap
  obtain ⟨pair,dc⟩ := go size
  obtain ⟨r,t,v⟩ := protect_register z
  change (( (code protect z).reg .a).read,((code protect z).reg .b).read) = _ ∧
    ((code protect z).reg .c).read=d
  refine ⟨?_,(congrArg Word.read v).trans dc⟩
  rw [r,t,show (z.reg .c).read=d from dc]
  by_cases p : d=0
  · have rem := congrArg Prod.snd pair
    change (z.reg .b).read = (if d ≤ 2*(x/2%d)+x%2 then (2*(x/2/d)+1,2*(x/2%d)+x%2-d)
      else (2*(x/2/d),2*(x/2%d)+x%2)).2 at rem
    rw [p] at rem ⊢
    simp only [Nat.mod_zero,Nat.zero_le,ite_true,Nat.sub_zero] at rem
    simp [rem]
    omega
  · rw [ite_eq_left p]
    exact pair.trans (Binary.divide_step x d (Nat.pos_of_ne_zero p))

theorem safe_scan (h : x<2^k) (cap : x<2^w) (divisor : d<2^w) (room : 1<2^w) :
    let f := drive safeDivision (load w 0 0 d) (binary k x)
    ((f.reg .a).read,(f.reg .b).read)=(x/d,x%d) ∧ (f.reg .c).read=d := by
  induction k generalizing x with
  | zero =>
    rw [show x=0 by omega,Nat.zero_div,Nat.zero_mod]
    exact ⟨Prod.ext (Word.read_digits (Nat.two_pow_pos _)) (Word.read_digits (Nat.two_pow_pos _)),
      Word.read_digits divisor⟩
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨q,dc⟩ := ih (x:=x/2) (by omega) (by omega)
    exact safe_round (congrArg Prod.fst q) (congrArg Prod.snd q) dc cap room

theorem safe_bound (h : Fits x k) (g : Fits d k) :
    Runs safeDivision (load (bank k) 0 0 d) (binary (k+1) x)
      (2*Binary.scanCap k) (scratch k) (quotient (x/d) (x%d)) := by
  apply static safe_short
  exact (safe_scan (Binary.high h) (bank_room (h.up (by omega))) (bank_room (g.up (by omega)))
    (Nat.one_lt_pow (by unfold bank;omega) (by decide))).1

end ECDLP.GroupReduction.BitMachine

