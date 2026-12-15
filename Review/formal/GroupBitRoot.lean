import Review.formal.GroupBitScan

/-!
Square-root scans consume two input bits per round. The trial square,
including a rejected trial, bounds all intermediate additions and shifts.
-/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false
open ECDLP.Gauss.Quotient.Recursion
open Word

variable {w k x a b : ℕ} {s : File w}

theorem shift_pair (u : Word w) (h l : Bool) (v : ℕ)
    (eq : 4*u.read + 2*h.toNat+l.toNat=v) (cap : v < 2^w) :
    (shifted (shifted u h) l).read = v := by
  have first := shifted_read u h (by omega)
  rw [shifted_read _ _ (by rw [first];omega),first]
  omega

theorem root_round (first : (s.reg .a).read=x/4) (second : (s.reg .b).read=a)
    (third : (s.reg .c).read=b) (size : x < 2^w) (cap : 4*b+2*(2*a)+1 < 2^w) :
    let f := code (root (low x, low (x/2))) s
    (f.reg .a).read=x ∧ ((f.reg .b).read,(f.reg .c).read) =
      (if 4*b+2*(2*a)+1 ≤ x then (2*a+1,4*b+2*(2*a)+1) else (2*a,4*b)) := by
  have xeq := shift_pair (s.reg .a) (low (x/2)) (low x) x
    (by rw [first,low_val,low_val];omega) size
  have heq := shift_pair (s.reg .b) false true (2*(2*a)+1)
    (by rw [second,Bool.toNat_false,Bool.toNat_true];omega) (by omega)
  have seq := shift_pair (s.reg .c) false false (4*b)
    (by rw [third,Bool.toNat_false];omega) (by omega)
  obtain ⟨ha,hb,hc⟩ := root_register s (low x,low (x/2))
  refine ⟨(congrArg Word.read ha).trans xeq,?_⟩
  rw [hb,hc,diff_borrow,xeq,added_read _ _ (by rw [heq,seq]; omega),heq,seq]
  by_cases e : 4*b+2*(2*a)+1 ≤ x
  · have miss : ¬ x < 2*(2*a)+1+4*b := by omega
    simp only [ite_eq_left e,decide_eq_false miss,Bool.not_false,Bool.false_eq_true,ite_false]
    rw [shifted_read _ _ (by rw [second,Bool.toNat_true]; omega),
      added_read _ _ (by rw [heq,seq]; omega),heq,seq,second,Bool.toNat_true]
    exact Prod.ext rfl (by dsimp only;omega)
  · have hit : x < 2*(2*a)+1+4*b := by omega
    simp only [ite_eq_right e,decide_eq_true hit,Bool.not_true,ite_true]
    rw [shifted_read _ _ (by rw [second,Bool.toNat_false]; omega),seq,second]
    rfl

theorem root_scan (w k x : ℕ) (bound : x < 4^k) (cap : (Binary.root k x).peak < 2^w) :
    let f := drive root (load w 0 0 0) (quaternary k x)
    (f.reg .a).read=x ∧ ((f.reg .b).read,(f.reg .c).read)=(Binary.root k x).out := by
  induction k generalizing x with
  | zero =>
    rw [show x=0 by omega]
    exact ⟨read_digits (Nat.two_pow_pos _),
      Prod.ext (read_digits (Nat.two_pow_pos _)) (read_digits (Nat.two_pow_pos _))⟩
  | succ k ih =>
    rw [Binary.root] at cap ⊢
    simp only [max_lt_iff] at cap
    rw [pow_succ] at bound
    obtain ⟨v,ab⟩ := ih (x/4) (by omega) cap.1
    exact root_round v (congrArg Prod.fst ab) (congrArg Prod.snd ab) cap.2.1 cap.2.2

end ECDLP.GroupReduction.BitMachine

