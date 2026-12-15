import Review.formal.BitTree

/-!
# Compilation of the fixed arithmetic language to stack programs

Within a counted loop the first four accessible stacks are the
remaining count, current index, original input and live accumulator.
Each execution of the step restores the layout from scratch.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM

def applyOp (o : Op) :=
  split ▷ₛ takeNum ▷ₛ .under takeNum ▷ₛ arithmeticCode o ▷ₛ encode

def choose (c a b : Prog) :=
  Prog.copy ▷ₛ c ▷ₛ takeNum ▷ₛ .test nonempty (.erase ▷ₛ a) (.erase ▷ₛ b)

def byOne (o : Op) := literal (num 1) ▷ₛ .swap ▷ₛ arithmeticCode o

def combine := encode ▷ₛ .swap ▷ₛ .under merge ▷ₛ merge

def iteration (b : Prog) :=
  byOne .sub ▷ₛ .under (.duplicatePair ▷ₛ byOne .add ▷ₛ .under (.under (combine ▷ₛ b)))

def recycle := Prog.finish ▷ₛ .erase ▷ₛ .erase

def collect (c a b : Prog) :=
  Prog.copy ▷ₛ c ▷ₛ takeNum ▷ₛ .under (.copy ▷ₛ .under a) ▷ₛ
    .under .start ▷ₛ .loop nonempty (iteration b) ▷ₛ recycle

def compile : Cmd → Prog
  | .lit a => replace a
  | .arg => .skip
  | .first => left
  | .second => right
  | .tag => getTag
  | .op o => applyOp o
  | .seq a b => compile a ▷ₛ compile b
  | .pair a b => .copy ▷ₛ compile a ▷ₛ .under (compile b) ▷ₛ merge
  | .branch c a b => choose (compile c) (compile a) (compile b)
  | .fold c a b => collect (compile c) (compile a) (compile b)

def frames : Cmd → ℕ
  | .seq a b | .pair a b => frames a+frames b+1
  | .branch c a b | .fold c a b => frames c+frames a+frames b+1
  | _ => 1

def budget (M : ℕ) := 8*fee (2*M+2)+8192*(M+1)

theorem price (M : ℕ) : 8*fee (2*M+2)+8192*(M+1) ≤ budget M := le_rfl

theorem frames_pos (c : Cmd) : 0 < frames c := by cases c <;> simp [frames]

theorem Eval.input (c : Cmd) (x : Data) : x.size ≤ (c.eval x).peak := by
  induction c generalizing x with
  | seq a b ih _ => exact (ih x).trans (by simp only [Cmd.eval,Run.thenDo];omega)
  | branch a b c ih _ _ => exact (ih x).trans (by simp only [Cmd.eval,Run.thenDo];omega)
  | fold a b c ih _ _ => exact (ih x).trans (by simp only [Cmd.eval,Run.thenDo];omega)
  | _ =>
    simp only [Cmd.eval,Run.atom,Run.pair]
    omega

theorem take_mono {i n : ℕ} (h : i ≤ n) : (num i).length ≤ (num n).length :=
  num_short (h.trans_lt (num_high n))

theorem empty_num (n : ℕ) : nonempty (num n).head?=false ↔ n=0 := by
  by_cases z : n=0
  · subst n
    rw [num_zero]
    exact iff_of_true rfl rfl
  rw [num_cons z]
  exact iff_of_false Bool.noConfusion z

theorem byOne_eq (o : Op) (i M : ℕ) (s : Pile) (v : (num i).length ≤ M) :
    Fast (byOne o) (num i::s) (num (o.run i 1)::s) (fee (2*M+2)+6) := by
  have a : (num 1).length=1 := by rw [num_cons (by decide),show 1/2=0 by decide,num_zero];rfl
  have r := fee_mono (show BitStacks.width i 1 ≤ 2*M+2 by unfold BitStacks.width;omega)
  exact (literal_eq (num 1) (num i::s) ≫ₛ Fast.swap _ _ _ ≫ₛ arithmetic_eq o i 1 s).weaken
    (by omega)

theorem combine_eq (x z : Data) (i : ℕ) (s : Pile) :
    Fast combine (num i::wire x::wire z::s)
      (wire (.pair x (.pair (.n i) z))::s) (64*(x.size+(Data.n i).size+1)) := by
  have h := encode_eq i (wire x::wire z::s) ≫ₛ Fast.swap _ _ _ ≫ₛ
    (merge_eq (.n i) z s).under _ ≫ₛ merge_eq x _ _
  have u := num_len i
  exact h.weaken (by rw [Data.size_n];omega)

theorem applyOp_eq (o : Op) (x : Data) (M : ℕ) (s : Pile)
    (v : x.size ≤ M) (r : (Data.n (o.run x.first.num x.second.num)).size ≤ M) :
    Fast (applyOp o) (wire x::s) (wire (.n (o.run x.first.num x.second.num))::s)
      (fee (2*M+2)+256*(M+1)) := by
  have q := split_spec x s ≫ₛ takeNum_spec x.first _ ≫ₛ (takeNum_spec x.second s).under _ ≫ₛ
    arithmetic_eq o _ _ s ≫ₛ encode_eq _ _
  have u := sub_sizes x
  have a := num_size x.first
  have b := num_size x.second
  have c := num_len (o.run x.first.num x.second.num)
  have e := fee_mono (show BitStacks.width x.first.num x.second.num ≤ 2*M+2 by
    unfold BitStacks.width;omega)
  rw [Data.size_n] at r
  exact q.weaken (by omega)

end ECDLP.BitStacks

