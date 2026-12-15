import Review.formal.BitCompile

/-!
# One iteration, with all retained symbols charged

The step's saved input and two short counters are outside its private
work area. A fresh paired input is consumed on each iteration. The only
unbounded traversal is the counted loop itself.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM
variable {M : ℕ} {c d e : Cmd}

def Supports (c : Cmd) : Prop :=
  ∀ (x : Data) (M : ℕ), (c.eval x).peak ≤ M → ∀ s : Pile,
    Runs (compile c) (wire x::s) (wire (c.eval x).out::s)
      ((c.eval x).ticks*budget M) (mass s+frames c*budget M)

theorem one_step (h : Supports c) (x y : Data) (i r M : ℕ) (s : Pile)
    (lr : (num r).length ≤ M) (li : (num (i+1)).length ≤ M)
    (p : (c.eval (.pair x (.pair (.n i) y))).peak ≤ M) :
    let v := c.eval (.pair x (.pair (.n i) y))
    Runs (iteration (compile c)) (num r::num i::wire x::wire y::s)
      (num (r-1)::num (i+1)::wire x::wire v.out::s)
      (v.ticks*budget M+budget M-1)
      (mass s+(frames c+1)*budget M) := by
  have a := Eval.input c (.pair x (.pair (.n i) y))
  have b : (num i).length ≤ M := (take_mono (Nat.le_succ i)).trans li
  have g := h _ M p s
  have z := (combine_eq x y i s).space ≫ₘ g
  have u := (Fast.duplicatePair (num i) (wire x) (wire y::s)).space ≫ₘ
    (byOne_eq .add i M _ b).space ≫ₘ (z.under (wire x)).under (num (i+1))
  have t := (byOne_eq .sub r M _ lr).space ≫ₘ u.under (num (r-1))
  have w := price M
  have l := wire_len x
  have v := wire_len y
  have q := take_mono (Nat.sub_le r 1)
  simp only [Data.size_pair] at a
  refine t.weaken ?_ ?_
  · omega
  · simp only [mass_cons,Nat.add_mul,one_mul]
    omega

def state (x : Data) (n i : ℕ) (v : Run) (s : Pile) :=
  num (n-i)::num i::wire x::wire v.out::s

theorem go_le (x : Data) (c : Cmd) (u : Run) (i : ℕ) :
    u.peak ≤ (Run.go x c.eval u i).peak ∧ u.ticks ≤ (Run.go x c.eval u i).ticks := by
  induction i with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ i ih =>
    simp only [Run.go,Run.next]
    omega

theorem walk (h : Supports c) (x : Data) (u : Run) (n i M : ℕ) (s : Pile)
    (q : (num n).length ≤ M) (a : i ≤ n)
    (b : (Run.go x c.eval u i).peak ≤ M)
    (v : Runs (.loop nonempty (iteration (compile c))) (state x n i (Run.go x c.eval u i) s)
      t j m) :
    Runs (.loop nonempty (iteration (compile c))) (state x n 0 u s) t
      (j+((Run.go x c.eval u i).ticks-u.ticks)*budget M)
      (max m (mass s+(frames c+1)*budget M)) := by
  induction i generalizing j m with
  | zero =>
    exact v.weaken (Nat.le_add_right _ _) (le_max_left ..)
  | succ i ih =>
    let r := Run.go x c.eval u i
    let z := c.eval (.pair x (.pair (.n i) r.out))
    change max r.peak z.peak ≤ M at b
    have a' := one_step h x r.out i (n-i) M s ((take_mono (Nat.sub_le ..)).trans q)
      ((take_mono a).trans q) ((le_max_right _ _).trans b)
    have nn : nonempty (num (n-i)).head? = true := by
      apply Bool.eq_true_of_not_eq_false
      exact mt (empty_num _).mp (by omega)
    have d : n-i-1=n-(i+1) := by omega
    rw [d] at a'
    have p := a'.more v nn rfl
    have e := ih (by omega) ((le_max_left _ _).trans b) p
    change Runs _ _ _ (j+(r.ticks+z.ticks+1-u.ticks)*budget M) _
    have le : u.ticks ≤ r.ticks := (go_le x c u i).2
    have k : r.ticks+z.ticks+1-u.ticks = (r.ticks-u.ticks)+z.ticks+1 := by omega
    rw [k,Nat.add_mul,Nat.add_mul,one_mul]
    have y := price M
    apply e.weaken
    · change z.ticks*budget M+budget M-1+j+1+(r.ticks-u.ticks)*budget M ≤ _
      omega
    · omega

end ECDLP.BitStacks

