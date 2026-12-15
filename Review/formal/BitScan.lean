import Review.formal.BitRules

/-!
# Single scans and linear-time word operations
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}

variable {w : Symbol → Prog}

def nonempty : Option Symbol → Bool := Option.isSome

def Prog.read (w : Symbol → Prog) : Prog :=
  .peek fun o => match o with
  | none => .skip
  | some b => .pop ▷ₛ w b

def Prog.scan (w : Symbol → Prog) : Prog :=
  .loop nonempty (.read (fun a => .under (w a))) ▷ₛ .finish

theorem Fast.read (w : Symbol → Prog) (a : Symbol) (v : Fast (w a) (x::s) t i) :
    Fast (.read w) ((a::x)::s) t (i+3) := by
  unfold Prog.read
  apply Fast.weaken _ (show 1+i+1+1 ≤ i+3 by omega)
  apply Fast.peek
  exact pop a x s ≫ₛ v

theorem Fast.parts (h : Fast (p ▷ₛ q) s u i) :
    ∃ t j k, Fast p s t j ∧ Fast q t u k ∧ j+k+1 ≤ i := by
  obtain ⟨_,_,v,g⟩ := h
  cases v with
  | seq a b => exact ⟨_,_,_,⟨_,_,a,le_rfl⟩,⟨_,_,b,le_rfl⟩,g⟩

theorem Fast.scan_nil (w : Symbol → Prog) (s : Pile) : Fast (.scan w) ([]::s) s 3 :=
  stop (x:=[]) (g:=nonempty) rfl s _ ≫ₛ finish s

theorem Fast.scan_cons (v : Fast (w a) s t i) (h : Fast (.scan w) (x::t) u j)
    (same : t.length = s.length) : Fast (.scan w) ((a::x)::s) u (i+j+5) := by
  obtain ⟨_,_,_,b,c,q⟩ := h.parts
  have r := read (fun a => .under (w a)) a (v.under x)
  exact (r.more b rfl (by rw [List.length_cons,same]) ≫ₛ c).weaken (by omega)

namespace Prog

def erase := scan fun _ => skip
def transfer (f : Symbol → Symbol) := scan fun a => put (f a)
def rev := under start ▷ₛ transfer id
def map (f : Symbol → Symbol) := rev ▷ₛ under start ▷ₛ transfer f
def append := rev ▷ₛ transfer id
def double := scan fun a => put a ▷ₛ under (put a)
def copy := rev ▷ₛ under (start ▷ₛ start) ▷ₛ double

end Prog

namespace Fast

theorem erase (x : Strip) (s : Pile) : Fast .erase (x::s) s (6*x.length+3) := by
  induction x with
  | nil => exact scan_nil _ _
  | cons a x ih =>
    unfold Prog.erase at *
    exact (scan_cons (w:=fun _ => .skip) (a:=a) (skip s) ih rfl).weaken
      (by rw [List.length_cons];omega)

theorem transfer (f : Symbol → Symbol) (x y : Strip) (s : Pile) :
    Fast (.transfer f) (x::y::s) ((x.reverse.map f ++ y)::s) (6*x.length+3) := by
  induction x generalizing y with
  | nil => exact scan_nil _ _
  | cons a x ih =>
    have q := scan_cons (w:=fun a => .put (f a)) (a:=a) (put (f a) y s) (ih _) rfl
    exact (q.equal (by simp)).weaken (by rw [List.length_cons];omega)

theorem rev (x : Strip) (s : Pile) : Fast .rev (x::s) (x.reverse::s) (6*x.length+6) := by
  have a := (start s).under x ≫ₛ transfer id x [] s
  exact (a.equal (by simp)).weaken (by omega)

theorem map (f : Symbol → Symbol) (x : Strip) (s : Pile) :
    Fast (.map f) (x::s) (x.map f::s) (12*x.length+13) := by
  have r := rev x s ≫ₛ (start s).under _ ≫ₛ transfer f _ [] s
  exact (r.equal (by simp)).weaken (by rw [List.length_reverse];omega)

theorem append (x y : Strip) (s : Pile) :
    Fast .append (x::y::s) ((x++y)::s) (12*x.length+10) := by
  have r := rev x (y::s) ≫ₛ transfer id _ y s
  exact (r.equal (by simp)).weaken (by rw [List.length_reverse];omega)

theorem double (x y z : Strip) (s : Pile) : Fast .double (x::y::z::s)
    ((x.reverse++y)::(x.reverse++z)::s) (9*x.length+3) := by
  induction x generalizing y z with
  | nil => exact scan_nil _ _
  | cons a x ih =>
    have v := put a y (z::s) ≫ₛ (put a z s).under _
    have b := scan_cons (w:=fun a => .put a ▷ₛ .under (.put a)) (a:=a) v (ih _ _) rfl
    exact (b.equal (by simp)).weaken (by rw [List.length_cons];omega)

theorem copy (x : Strip) (s : Pile) : Fast .copy (x::s) (x::x::s) (15*x.length+15) := by
  have v := rev x s ≫ₛ (start s ≫ₛ start _).under _ ≫ₛ double _ [] [] s
  exact (v.equal (by simp)).weaken (by rw [List.length_reverse];omega)

end Fast

end ECDLP.BitStacks

