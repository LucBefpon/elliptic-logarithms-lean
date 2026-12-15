import Review.formal.GroupBitStatic

/-! Single-pass arithmetic and controlled register movement. -/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false
open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion

variable {w k x y : ℕ} {p : Body}

def tick (w : ℕ) := Machine.steps 1 w
def cells (w : ℕ) := Machine.space 1 w
def unit (d : Digit) : Tape Digit 1 := .cons d .nil

lemma one {s : File w} {d : Digit} {post : File w → Prop}
    (short : Short p) (a : post (code (p d) s)) :
    Runs p s (unit d) (tick w) (cells w) post := by
  refine ⟨⟨process p s.store (unit d),(Machine.execute_bound short _ _).1,?_⟩,
    fun _ => Machine.live_bound short _ _ _⟩
  rw [process_refine,File.store_view]
  exact a

def add : Body := fun _ => [plus .t .a .b]
def subtract : Body := fun _ =>
  [minus .d .a .b, ⟨.clear,.saved,.t,.a,.a⟩, choose .t .t .d]
def compare : Body := fun _ => [minus .t .a .b]
def shift : Body := fun d => [double .t .a (.bit d.1)]
def select : Body := fun d => [⟨.select,.bit d.1,.t,.a,.b⟩]
def nonzero : Body := fun _ => [⟨.any,.bit false,.t,.a,.a⟩]
def copy (dst src : Reg) : Body := fun _ => [⟨.copy,.bit false,dst,src,src⟩]

def writes (x : ℕ) (f : File w) := (f.reg .t).read=x
def signals (v : Bool) (f : File w) := f.flag=v

theorem copy_bound (dst src : Reg) (s : File w) :
    Runs (copy dst src) s (unit (false,false)) (tick w) (cells w)
      (fun f => f.reg dst = s.reg src ∧ ∀ i, i≠dst → f.reg i = s.reg i) := by
  refine one (fun _ => show 1 ≤ 10 by decide) ?_
  simp [copy,code,Sweep.act,Gate.copy_exact]
  intro i ne eq
  contradiction

theorem add_bound (h : x+y < 2^w) :
    Runs add (load w x y 0) (unit (false,false)) (tick w) (cells w) (writes (x+y)) := by
  refine one (fun _ => show 1 ≤ 10 by decide) ?_
  have a := Word.read_digits (w:=w) (x:=x) (by omega)
  have b := Word.read_digits (w:=w) (x:=y) (by omega)
  change (added (Word.digits w x) (Word.digits w y)).read = x+y
  rw [added_read _ _ (by rwa [a,b]),a,b]

theorem compare_bound (h : x < 2^w) (g : y < 2^w) :
    Runs compare (load w x y 0) (unit (false,false)) (tick w) (cells w)
      (signals (decide (x<y))) := by
  refine one (fun _ => show 1 ≤ 10 by decide) ?_
  change (diff (Word.digits w x) (Word.digits w y)).flag = _
  simp only [diff_borrow,Word.read_digits h,Word.read_digits g]

theorem subtract_bound (h : x < 2^w) (g : y < 2^w) :
    Runs subtract (load w x y 0) (unit (false,false)) (tick w) (cells w) (writes (x-y)) := by
  refine one (fun _ => show 3 ≤ 10 by decide) ?_
  let a := Word.digits w x
  let b := Word.digits w y
  let d := diff a b
  let z := Gate.clear.run d.flag a a
  change (Gate.select.run z.flag z.word d.word).word.read = x-y
  rw [show z = ⟨Tape.fill false w,d.flag⟩ from Gate.clear_exact ..,Gate.select_exact]
  have av : a.read=x := Word.read_digits h
  have bv : b.read=y := Word.read_digits g
  change Word.read (if (diff a b).flag then Tape.fill false w else (diff a b).word) = x-y
  simp only [diff_borrow,av,bv,decide_eq_true_eq]
  split
  · rw [Word.read_fill]; omega
  · rw [diff_read _ _ (by rw [av,bv];omega),av,bv]

theorem shift_bound (c : Bool) (h : 2*x+c.toNat < 2^w) :
    Runs shift (load w x 0 0) (unit (c,false)) (tick w) (cells w) (writes (2*x+c.toNat)) := by
  refine one (fun _ => show 1 ≤ 10 by decide) ?_
  have a := Word.read_digits (w:=w) (x:=x) (by omega)
  change (shifted (Word.digits w x) c).read = _
  rw [shifted_read _ _ (by rwa [a]),a]

theorem select_bound (c : Bool) (h : x < 2^w) (g : y < 2^w) :
    Runs select (load w x y 0) (unit (c,false)) (tick w) (cells w)
      (writes (if c then x else y)) := by
  refine one (fun _ => show 1 ≤ 10 by decide) ?_
  change (Gate.select.run c (Word.digits w x) (Word.digits w y)).word.read = _
  rw [Gate.select_exact]
  cases c <;> simp [Word.read_digits h,Word.read_digits g]

theorem nonzero_bound (h : x < 2^w) :
    Runs nonzero (load w x 0 0) (unit (false,false)) (tick w) (cells w)
      (signals (decide (x≠0))) := by
  refine one (fun _ => show 1 ≤ 10 by decide) ?_
  change (Gate.any.run false (Word.digits w x) (Word.digits w x)).flag = _
  simp [Gate.any_exact,Word.read_digits h]

theorem half_bound (h : Fits x (k+1)) :
    Runs divide (load (bank (k+1)) 0 0 2) (binary (k+2) x)
      (2*Binary.scanCap (k+1)) (scratch (k+1)) (quotient (x/2) (x%2)) :=
  divide_bound h (Fits.two.up (by omega)) (by decide)

end ECDLP.GroupReduction.BitMachine

