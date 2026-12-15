import Review.formal.PostPath
import Review.formal.BitFinite

/-!
# Stacks as tracks of one tape

Column zero is a fixed boundary mark. Column n+1 contains the symbols
at depth n from the bottoms of the stacks. Vacant columns are exactly
the background blank. The translation never moves left of the boundary.
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
open ECDLP.BitStacks (Symbol Strip)
open ECDLP.BitStacks.FiniteControl (File single Machine Op cells)
variable {k n i j l m N : ℕ}

abbrev Row (k : ℕ) := Fin k → Option Symbol
abbrev Letter (k : ℕ) := Bool × Row k
abbrev Grid (k : ℕ) := ℕ → Row k
def vacant : Row k := fun _ => none
def mark : Letter k := (true,vacant)
def body (v : File k) : Grid k := fun n j => (v j).reverse[n]?

def glyph (g : Grid k) : ℤ → Letter k
  | .ofNat 0 => mark
  | .ofNat (n+1) => (false,g n)
  | .negSucc _ => default

def At (g : Grid k) (i : ℕ) (U : Tape (Letter k)) : Prop :=
  ∀ z : ℤ, U.nth z = glyph g (i+z)

variable {f g h : Grid k} {U V : Tape (Letter k)}

theorem At.head (p : At g i U) : U.head = glyph g i := by simpa only [Tape.nth_zero,add_zero] using p 0

theorem At.right (p : At g i U) : At g (i+1) (U.move .right) := by
  intro z
  rw [Tape.move_right_nth,p]
  congr 1
  omega

theorem At.left (p : At g (i+1) U) : At g i (U.move .left) := by
  intro z
  rw [Tape.move_left_nth,p]
  congr 1
  omega

theorem At.put (p : At f (i+1) U) (same : ∀ j, j ≠ i → g j = f j) :
    At g (i+1) (U.write (false,g i)) := by
  intro z
  rw [Tape.write_nth]
  split
  · rename_i e
    subst z
    rw [add_zero]
    rfl
  · rw [p]
    generalize e : ((i+1 : ℕ):ℤ)+z = a
    cases a with
    | negSucc => rfl
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        change ((i+1:ℕ):ℤ)+z = ((n+1:ℕ):ℤ) at e
        rw [glyph,glyph,same n (by omega)]

theorem At.unique (p : At f i U) (q : At f i V) : U=V := by
  have e (z : ℤ) := (p z).trans (q z).symm
  have a : U.head = V.head := e 0
  have b : U.left=V.left := ListBlank.ext fun n => e (.negSucc n)
  have c : U.right=V.right := ListBlank.ext fun n => e (.ofNat (n+1))
  cases U
  cases V
  congr

def one (j : Fin k) (a : Symbol) : Letter k := (false,Function.update vacant j (some a))

def text (j : Fin k) (l : Strip) := mark::l.map (one j)

theorem literal (j : Fin k) (s : Strip) :
    At (body (single j s)) 0 (Tape.mk₁ (text j s.reverse)) := by
  intro z
  simp only [Nat.cast_zero,zero_add,Tape.mk₁,Tape.mk₂]
  cases z with
  | negSucc n =>
    change (ListBlank.mk ([] : List (Letter k))).nth n = _
    rw [ListBlank.nth_mk,←List.getD_default_eq_getI,List.getD_eq_getElem?_getD]
    rfl
  | ofNat n =>
    rw [show Int.ofNat n=(n:ℤ) from rfl,Tape.mk'_nth_nat,ListBlank.nth_mk,
      ←List.getD_default_eq_getI,List.getD_eq_getElem?_getD]
    cases n with
    | zero => rfl
    | succ n =>
      simp only [text,List.getElem?_cons_succ,List.getElem?_map,Int.natCast_succ]
      change (Option.map (one j) s.reverse[n]?).getD default = (false,body (single j s) n)
      cases e : s.reverse[n]? with
      | some a =>
        apply Prod.ext
        · rfl
        funext r
        by_cases y : r=j
        · subst r
          simp [one,body,single,e]
        · simp [one,body,single,y,vacant]
      | none =>
        apply Prod.ext
        · rfl
        change vacant=_
        funext r
        by_cases y : r=j
        · subst r
          simp [body,single,e,vacant]
        · simp [body,single,y,vacant]

end ECDLP.Post

