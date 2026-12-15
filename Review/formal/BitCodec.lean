import Review.formal.BitWire

/-!
# Encoding and decoding a single atom
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM

def addBit (a : Symbol) := Prog.put a ▷ₛ .put (sym true)
def encode := Prog.rev ▷ₛ .under (.repeatBits (sym false) 1) ▷ₛ
  .scan addBit ▷ₛ .put (sym false)

theorem mark_scan (x y : Strip) (s : Pile) :
    Fast (.scan addBit) (x::mark y::s) (mark (x.reverse++y)::s) (8*x.length+3) := by
  induction x generalizing y with
  | nil => exact Fast.scan_nil _ _
  | cons a x ih =>
    have v := Fast.put a (mark y) s ≫ₛ Fast.put (sym true) _ _
    have h := Fast.scan_cons (w:=addBit) (a:=a) v (ih (a::y)) rfl
    exact (h.equal (by simp)).weaken (by rw [List.length_cons];omega)

theorem encode_eq (n : ℕ) (s : Pile) :
    Fast encode (num n::s) (wire (.n n)::s) (14*(num n).length+20) := by
  have h := Fast.rev (num n) s ≫ₛ (Fast.repeatBits (sym false) s 1).under _ ≫ₛ
    mark_scan _ [] s ≫ₛ Fast.put (sym false) _ _
  exact (h.equal (by rw [List.reverse_reverse,List.append_nil]; rfl)).weaken
    (by rw [List.length_reverse];omega)

def on : Option Symbol → Bool
  | none => false
  | some a => bit a

def readBit := Prog.pop ▷ₛ .read fun b => .under (.put b)
def decode := Prog.pop ▷ₛ .under .start ▷ₛ .loop on readBit ▷ₛ .pop ▷ₛ .finish ▷ₛ .rev

theorem decode_scan (x y : Strip) (s : Pile) :
    Fast (.loop on readBit) (mark x::y::s) ([sym false]::(x.reverse++y)::s)
      (8*x.length+1) := by
  induction x generalizing y with
  | nil => exact Fast.stop (g:=on) (x:=[sym false]) rfl _ _
  | cons a x ih =>
    have v := Fast.pop (sym true) (a::mark x) (y::s) ≫ₛ
      Fast.read (fun b => .under (.put b)) a ((Fast.put a y s).under _)
    have h := v.more (ih _) rfl rfl
    exact (h.equal (by simp)).weaken (by rw [List.length_cons];omega)

theorem decode_eq (n : ℕ) (s : Pile) :
    Fast decode (wire (.n n)::s) (num n::s) (14*(num n).length+20) := by
  have v := Fast.pop (sym false) (mark (num n)) s ≫ₛ (Fast.start s).under _ ≫ₛ
    decode_scan _ [] s ≫ₛ Fast.pop (sym false) [] _ ≫ₛ Fast.finish _ ≫ₛ Fast.rev _ _
  exact (v.equal (by simp)).weaken (by simp only [List.append_nil,List.length_reverse];omega)

def literal : Strip → Prog
  | [] => .start
  | a::t => literal t ▷ₛ .put a

theorem literal_eq (x : Strip) (s : Pile) : Fast (literal x) s (x::s) (2*x.length+1) := by
  induction x with
  | nil => exact Fast.start s
  | cons a x ih =>
    exact (ih ≫ₛ Fast.put a x s).weaken (by rw [List.length_cons];omega)

end ECDLP.BitStacks

