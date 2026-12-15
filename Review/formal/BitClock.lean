import Review.formal.BitNumber

/-!
# Preparation of width and clock strings
The sum of the two actual binary lengths suffices as an upper bound
for each operand. The construction makes the lengths available in
unary, without any integer arithmetic instruction.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}

def unary (n : ℕ) : Strip := List.replicate n (sym false)
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate
theorem unary_succ (n : ℕ) : unary (n+1) = sym false :: unary n := List.replicate_succ

def Prog.putN (b : Symbol) : ℕ → Prog
  | 0 => .skip
  | n+1 => .put b ▷ₛ putN b n

def Prog.repeatBits (b : Symbol) (n : ℕ) := .start ▷ₛ putN b n

theorem Fast.putN (b : Symbol) (x : Strip) (s : Pile) (n : ℕ) :
    Fast (.putN b n) (x::s) ((List.replicate n b ++ x)::s) (2*n+1) := by
  induction n generalizing x with
  | zero => exact Fast.skip _
  | succ n ih =>
    have q := Fast.put b x s ≫ₛ ih _
    exact (q.equal (by rw [List.replicate_succ',List.append_assoc]; rfl)).weaken (by omega)

theorem Fast.repeatBits (b : Symbol) (s : Pile) (n : ℕ) :
    Fast (.repeatBits b n) s (List.replicate n b::s) (2*n+3) :=
  ((start s ≫ₛ putN b [] s n).equal (by simp)).weaken (by omega)

def Prog.duplicatePair := Prog.copy ▷ₛ .under .swap ▷ₛ .under .copy ▷ₛ .under (.under .swap)

theorem Fast.duplicatePair (x y : Strip) (s : Pile) :
    Fast .duplicatePair (x::y::s) (x::y::x::y::s) (15*(x.length+y.length)+39) := by
  have q := copy x (y::s) ≫ₛ (swap x y s).under _ ≫ₛ (copy y (x::s)).under _ ≫ₛ
    ((swap y x s).under _).under _
  exact q.weaken (by omega)

def Prog.clock (m c : ℕ) :=
  Prog.duplicatePair ▷ₛ .append ▷ₛ .under (.repeatBits (sym false) c) ▷ₛ
    .scan (fun _ => .putN (sym false) m)

theorem Fast.expand (m c : ℕ) (x : Strip) (s : Pile) :
    Fast (.scan (fun _ => .putN (sym false) m)) (x::unary c::s)
      (unary (m*x.length+c)::s) ((2*m+6)*x.length+3) := by
  induction x generalizing c with
  | nil => rw [List.length_nil,mul_zero,mul_zero,zero_add];exact Fast.scan_nil _ _
  | cons a x ih =>
    have v := (putN (sym false) (unary c) s m).equal
      (show (List.replicate m (sym false)++unary c)::s=unary (m+c)::s by
        rw [unary,unary,List.replicate_add])
    have q := scan_cons (w:=fun _ => .putN (sym false) m) (a:=a) v (ih (m+c)) rfl
    rw [List.length_cons,mul_add,mul_one,mul_add,mul_one]
    exact (q.equal (by rw [Nat.add_assoc])).weaken (by omega)

theorem Fast.clock (m c : ℕ) (x y : Strip) (s : Pile) (lo : m ≤ 2) (hi : c ≤ 6) :
    Fast (.clock m c) (x::y::s) (unary (m*(x.length+y.length)+c)::x::y::s)
      (80*(x.length+y.length+1)) := by
  have q := duplicatePair x y s ≫ₛ append _ _ _ ≫ₛ (repeatBits (sym false) _ c).under _ ≫ₛ
    expand m c _ _
  have a := Nat.mul_le_mul_right (x.length+y.length) (show 2*m+6 ≤ 10 by omega)
  exact (q.equal (by rw [List.length_append])).weaken (by rw [List.length_append];omega)

def width (x y : ℕ) := (num x).length+(num y).length

theorem below (x y : ℕ) : x < 2^width x y ∧ y < 2^width x y :=
  ⟨(num_high x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)),
    (num_high y).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))⟩

theorem width_bound (x y : ℕ) : width x y ≤ bits x+bits y :=
  Nat.add_le_add (num_len x) (num_len y)

end ECDLP.BitStacks

