import Review.formal.GaussGrowth

/-!
# Binary data and fixed first-order programs for uniform complexity

The input, every intermediate value and the result are finite trees.
One tag bit separates an atom with its binary magnitude from a pair.
The size counts the payload and tags. A self-delimiting encoding
can double this quantity. Instructions charge a dispatch for every
arithmetic operation, branch, loop iteration and structural combinator.
The live bound includes the input and output of each primitive, and
the retained frames of all unfinished calls. A counted loop overwrites
its accumulator. No closures or free calls to mathematical functions
are part of the program syntax.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}

inductive Data where
  | n (v : ℕ)
  | pair (x y : Data)
  deriving Inhabited, Repr, DecidableEq

namespace Data

def size : Data → ℕ
  | .n a => bits a+1
  | .pair x y => x.size + y.size + 1

def num : Data → ℕ
  | .n a => a
  | .pair _ _ => 0

def first : Data → Data
  | .n _ => .n 0
  | .pair a _ => a

def second : Data → Data
  | .n _ => .n 0
  | .pair _ b => b

def tag : Data → ℕ
  | .n _ => 0
  | .pair _ _ => 1

@[simp] theorem size_n (a : ℕ) : (n a).size = bits a+1 := rfl
@[simp] theorem size_pair (x y : Data) : (pair x y).size = x.size+y.size+1 := rfl
@[simp] theorem num_n (a : ℕ) : (n a).num = a := rfl
@[simp] theorem first_pair (x y : Data) : (pair x y).first = x := rfl
@[simp] theorem second_pair (x y : Data) : (pair x y).second = y := rfl
end Data

def encI (z : ℤ) := Data.pair (.n z.toNat) (.n (-z).toNat)
def encQ (q : ℚ) := Data.pair (encI q.num) (.n q.den)
def pack (l : List Data) := l.foldr Data.pair (.n 0)
def table {n : ℕ} (f : Fin n → Data) := pack (List.ofFn f)

inductive Op where
  | add | sub | mul | div | mod | sqrt | log2 | gcd | lt | le | eq
  deriving Inhabited, Repr

def Op.run : Op → ℕ → ℕ → ℕ
  | .add,x,y => x+y
  | .sub,x,y => x-y
  | .mul,x,y => x*y
  | .div,x,y => x/y
  | .mod,x,y => x%y
  | .sqrt,x,_ => x.sqrt
  | .log2,x,_ => x.log2
  | .gcd,x,y => x.gcd y
  | .lt,x,y => (decide (x<y)).toNat
  | .le,x,y => (decide (x≤y)).toNat
  | .eq,x,y => (decide (x=y)).toNat

inductive Cmd where
  | lit (a : ℕ)
  | arg | first | second | tag
  | op (o : Op)
  | seq (a b : Cmd)
  | pair (a b : Cmd)
  | branch (test yes no : Cmd)
  | fold (count seed step : Cmd)
  deriving Inhabited, Repr

structure Run where
  out : Data
  ticks : ℕ
  peak : ℕ
  fits : out.size ≤ peak

namespace Run

def atom (x y : Data) : Run := ⟨y,1,x.size+y.size+1, by omega⟩

def thenDo (u v : Run) : Run :=
  ⟨v.out,u.ticks+v.ticks+1,u.peak+v.peak+1,by have := v.fits; omega⟩

def pair (x : Data) (u v : Run) : Run :=
  ⟨.pair u.out v.out,u.ticks+v.ticks+1,x.size+u.peak+v.peak+1,by
    rw [Data.size_pair]
    have := u.fits
    have := v.fits
    omega⟩

def next (u v : Run) : Run :=
  ⟨v.out,u.ticks+v.ticks+1,max u.peak v.peak,v.fits.trans (le_max_right _ _)⟩

def go (x : Data) (step : Data → Run) (seed : Run) : ℕ → Run
  | 0 => seed
  | i+1 =>
    let u := go x step seed i
    next u (step (.pair x (.pair (.n i) u.out)))

end Run

def Cmd.eval : Cmd → Data → Run
  | .lit a,x => .atom x (.n a)
  | .arg,x => .atom x x
  | .first,x => .atom x x.first
  | .second,x => .atom x x.second
  | .tag,x => .atom x (.n x.tag)
  | .op o,x => .atom x (.n (o.run x.first.num x.second.num))
  | .seq a b,x =>
    let u := a.eval x
    .thenDo u (b.eval u.out)
  | .pair a b,x => .pair x (a.eval x) (b.eval x)
  | .branch c a b,x =>
    let u := c.eval x
    .thenDo u (if u.out.num = 0 then b.eval x else a.eval x)
  | .fold c a b,x =>
    let n := c.eval x
    .thenDo n (Run.go x b.eval (a.eval x) n.out.num)

def scaleAt (s : Scale ι) (r : κ → ι) : Scale κ := s.reindex r

theorem poly_pull {s : Scale ι} {f : ι → ℕ} (h : Poly s f) (r : κ → ι) :
    Poly (scaleAt s r) (fun j => f (r j)) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun _ => h _⟩

theorem subexp_pull {s : Scale ι} {f : ι → ℕ} (h : Subexp s f) (r : κ → ι) :
    Subexp (scaleAt s r) (fun j => f (r j)) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun _ => h _⟩

structure Env (ι : Type) where
  s : Scale ι
  arg : ι → Data
  room : Poly s (fun i => (arg i).size)

def Env.pull (e : Env ι) (r : κ → ι) : Env κ :=
  ⟨scaleAt e.s r,fun i => e.arg (r i),poly_pull e.room r⟩

def Env.push (e : Env ι) (f : ι → Data) (p : Poly e.s (fun i => (f i).size)) : Env ι :=
  ⟨e.s,fun i => .pair (e.arg i) (f i),(e.room.add p).add (Bound.lit _ 1)⟩

def Build (e : Env ι) (f : ι → Data) : Prop :=
  ∃ c : Cmd, (∀ i, (c.eval (e.arg i)).out = f i) ∧
    Subexp e.s (fun i => (c.eval (e.arg i)).ticks) ∧
    Poly e.s (fun i => (c.eval (e.arg i)).peak)

abbrev NatE (e : Env ι) (f : ι → ℕ) := Build e (fun i => .n (f i))
abbrev IntE (e : Env ι) (f : ι → ℤ) := Build e (fun i => encI (f i))
abbrev RatE (e : Env ι) (f : ι → ℚ) := Build e (fun i => encQ (f i))
abbrev BoolE (e : Env ι) (f : ι → Bool) := NatE e (fun i => (f i).toNat)

end ECDLP.RAM

