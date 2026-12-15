import Review.formal.BitInput

/-!
# The public clock for Euclidean division
It is generated from widths alone. The program stores a single unary
width while constructing the list of cycle and commit markers.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}

def quiet := digit (false,false)
def commit := digit (true,false)

def pulse := Prog.copy ▷ₛ .under (.transfer (fun _ => quiet) ▷ₛ .put commit)

theorem pulse_eq (w : ℕ) (z : Strip) (s : Pile) :
    Fast pulse (unary w::z::s) (unary w::(commit::(List.replicate w quiet++z))::s)
      (21*w+22) := by
  have v := Fast.copy (unary w) (z::s) ≫ₛ
    (Fast.transfer (fun _ => quiet) (unary w) z s ≫ₛ Fast.put commit _ _).under _
  exact (v.equal (by simp [unary])).weaken (by simp only [unary_length];omega)

def series (w n : ℕ) := digits (Euclidean.series w n).toList

theorem pad_eq {k : ℕ} (x : Tape Digit k) (w : ℕ) :
    digits (Euclidean.pad x w).toList = List.replicate w quiet ++ digits x.toList := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Euclidean.pad,Tape.toList,List.replicate_succ]
    exact congrArg (List.cons quiet) ih

theorem series_succ (w n : ℕ) : series w (n+1) = commit::(List.replicate w quiet++series w n) := by
  unfold series
  rw [Euclidean.series,Tape.toList]
  exact congrArg (List.cons commit) (pad_eq _ _)

theorem series_len (w n : ℕ) : (series w n).length = (w+1)*n := by
  simp only [series,digits,List.length_map,Tape.length]

theorem pulse_scan (w n : ℕ) (z : Strip) (s : Pile) :
    Fast (.scan fun _ => pulse) (unary n::unary w::z::s)
      (unary w::(series w n++z)::s) ((21*w+27)*n+3) := by
  induction n generalizing z with
  | zero => rw [mul_zero];exact Fast.scan_nil _ _
  | succ n ih =>
    rw [unary_succ,series_succ]
    have q := Fast.scan_cons (w:=fun _ => pulse) (a:=sym false) (pulse_eq w z s) (ih _) rfl
    have rot (l : Strip) : series w n ++ commit::(List.replicate w quiet++l) =
        commit::(List.replicate w quiet++(series w n++l)) := by
      clear ih q
      induction n with
      | zero => rfl
      | succ n e => rw [series_succ];simp only [List.cons_append,List.append_assoc,e]
    exact (q.equal (by simp only [rot,List.cons_append,List.append_assoc])).weaken
      (by rw [Nat.mul_succ];omega)

def euclid := Prog.clock 2 2 ▷ₛ .under (.clock 1 2) ▷ₛ
  .under (.under (.erase ▷ₛ .erase ▷ₛ .start)) ▷ₛ
  .scan (fun _ => pulse) ▷ₛ .erase ▷ₛ .rev

theorem euclid_eq (x y : ℕ) (s : Pile) :
    let k := BitStacks.width x y
    Fast euclid (num x::num y::s) (digits (Euclidean.series (k+2) (2*k+2)).toList.reverse::s)
      (512*(k+1)^2) := by
  let k := BitStacks.width x y
  let w := k+2
  let n := 2*k+2
  have c := Fast.clock 1 2 (num x) (num y) s (by decide) (by decide)
  rw [one_mul] at c
  have q := Fast.clock 2 2 (num x) (num y) s (by decide) (by decide) ≫ₛ c.under _ ≫ₛ
    ((Fast.erase _ _ ≫ₛ Fast.erase _ _ ≫ₛ Fast.start _).under _).under _ ≫ₛ
    pulse_scan w n [] s ≫ₛ Fast.erase _ _ ≫ₛ Fast.rev _ _
  refine (q.equal (by simp only [List.append_nil,series,digits,List.map_reverse];rfl)).weaken ?_
  simp only [unary_length,List.length_append,series_len,List.length_nil]
  unfold w n k BitStacks.width
  nlinarith

end ECDLP.BitStacks

