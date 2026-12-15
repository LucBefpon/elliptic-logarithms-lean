import Review.formal.GroupBitBodies
import Review.formal.GaussColumnCharge

/-!
Bisimulation of the fixed register programs with the natural-number
reference scans. Every recursive prefix uses the same physical width.
The peak hypothesis bounds each used addition and each shifted value.
-/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false
open ECDLP.Gauss.Quotient.Recursion
open Word

variable {w k x y d a b : ℕ} {s : File w}

theorem times_round (left : (s.reg .a).read=a) (right : (s.reg .b).read=x)
    (cap : (if y%2=0 then 2*a else 2*a+x) < 2^w) :
    let f := code (times (low y,false)) s
    (f.reg .a).read = (if y%2=0 then 2*a else 2*a+x) ∧ (f.reg .b).read=x := by
  obtain ⟨ha,hb⟩ := times_register s (low y,false)
  refine ⟨?_,(congrArg Word.read hb).trans right⟩
  rw [ha]
  have le : 2*a < 2^w := by split at cap <;> omega
  have v := shifted_read (s.reg .a) false (by simpa [left] using le)
  simp only [left,Bool.toNat_false,Nat.add_zero] at v
  by_cases e : y%2=0
  · simp [low,e,v]
  · rw [ite_eq_right e,ite_eq_left (show low y=true from decide_eq_true (by omega))]
    rw [added_read _ _ (by rw [v,right]; simpa [e] using cap),v,right]

theorem times_scan (w k x y : ℕ) (cap : (Binary.times k x y).peak < 2^w) :
    let f := drive times (load w 0 x 0) (binary k y)
    (f.reg .a).read=(Binary.times k x y).out ∧ (f.reg .b).read=x := by
  induction k generalizing y with
  | zero =>
    change max x y < 2^w at cap
    exact ⟨read_digits (Nat.two_pow_pos _),read_digits ((le_max_left ..).trans_lt cap)⟩
  | succ k ih =>
    rw [Binary.times] at cap ⊢
    simp only [max_lt_iff] at cap
    obtain ⟨a,b⟩ := ih (y/2) cap.1
    exact times_round a b cap.2.2

theorem divide_round (first : (s.reg .a).read=a) (second : (s.reg .b).read=b)
    (third : (s.reg .c).read=d) (cap : 2*b+x%2 < 2^w)
    (fit : (if d ≤ 2*b+x%2 then (2*a+1,2*b+x%2-d) else (2*a,2*b+x%2)).1 < 2^w) :
    let f := code (divide (low x,false)) s
    ((f.reg .a).read,(f.reg .b).read) =
      (if d ≤ 2*b+x%2 then (2*a+1,2*b+x%2-d) else (2*a,2*b+x%2)) ∧
      (f.reg .c).read=d := by
  obtain ⟨ha,hb,hc⟩ := divide_register s (low x,false)
  refine ⟨?_,(congrArg Word.read hc).trans third⟩
  rw [ha,hb]
  have v := shifted_read (s.reg .b) (low x) (by rwa [second,low_val])
  rw [second,low_val] at v
  rw [diff_borrow,v,third]
  split_ifs at fit with e
  · simp only [e,ite_true,decide_eq_false (Nat.not_lt.mpr e),Bool.not_false,
      Bool.false_eq_true,ite_false]
    rw [shifted_read _ _ (by rw [first];exact fit),first,diff_read _ _ (by rwa [v,third]),v,third]
    rfl
  · simp only [ite_eq_right e,decide_eq_true (Nat.lt_of_not_ge e),Bool.not_true,ite_true]
    rw [shifted_read _ _ (by rw [first];exact fit),first,v]
    rfl

theorem divide_scan (w k x d : ℕ) (cap : (Binary.divide k x d).peak < 2^w) :
    let f := drive divide (load w 0 0 d) (binary k x)
    ((f.reg .a).read,(f.reg .b).read)=(Binary.divide k x d).out ∧ (f.reg .c).read=d := by
  induction k generalizing x with
  | zero =>
    change max x d < 2^w at cap
    exact ⟨Prod.ext (read_digits (Nat.two_pow_pos _)) (read_digits (Nat.two_pow_pos _)),
      read_digits ((le_max_right ..).trans_lt cap)⟩
  | succ k ih =>
    rw [Binary.divide] at cap ⊢
    simp only [max_lt_iff] at cap
    obtain ⟨ab,d⟩ := ih (x/2) cap.1
    exact divide_round (congrArg Prod.fst ab) (congrArg Prod.snd ab) d cap.2.2.1 cap.2.2.2

end ECDLP.GroupReduction.BitMachine

