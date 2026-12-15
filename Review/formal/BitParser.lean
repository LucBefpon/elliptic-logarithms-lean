import Review.formal.BitCodec

/-!
# Splitting off a tree by a single stack program

A unary stack counts the roots that have yet to be read. An atom
removes one root and a pair adds one. No depth bound is an input.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM

def carryDigit := Prog.pop ▷ₛ .read fun a =>
  .under (.under (.put (sym true) ▷ₛ .put a))

def carryAtom := Prog.loop on carryDigit ▷ₛ .pop ▷ₛ .under (.under (.put (sym false)))

theorem carry_loop (x y z r : Strip) (s : Pile) :
    Fast (.loop on carryDigit) ((mark x++z)::r::y::s)
      ((sym false::z)::r::((mark x).reverse.tail++y)::s) (11*x.length+1) := by
  induction x generalizing y with
  | nil => exact Fast.stop (x:=sym false::z) (g:=on) rfl _ _
  | cons a x ih =>
    have q := Fast.pop (sym true) (a::(mark x++z)) (r::y::s) ≫ₛ
      Fast.read (fun b => .under (.under (.put (sym true) ▷ₛ .put b))) a
        (((Fast.put (sym true) y s ≫ₛ Fast.put a _ _).under r).under _)
    have v := q.more (ih _) rfl rfl
    have k : (mark x).reverse ≠ [] := by
      intro h
      have u := congrArg List.length h
      rw [List.length_reverse,mark_len,List.length_nil] at u
      omega
    refine (v.equal ?_).weaken (by rw [List.length_cons];omega)
    rw [mark,List.reverse_cons,List.reverse_cons]
    generalize (mark x).reverse = a' at *
    cases a' with
    | nil => contradiction
    | cons => simp

theorem carry_eq (x y z r : Strip) (s : Pile) :
    Fast carryAtom ((mark x++z)::r::y::s) (z::r::((mark x).reverse++y)::s)
      (11*x.length+7) := by
  have a := carry_loop x y z r s ≫ₛ Fast.pop (sym false) z _ ≫ₛ
    ((Fast.put (sym false) _ s).under r).under z
  have eq (x : Strip) : (mark x).reverse = sym false::(mark x).reverse.tail := by
    induction x with
    | nil => rfl
    | cons b x ih => rw [mark,List.reverse_cons,List.reverse_cons,ih];rfl
  exact (a.equal (by conv => rhs; rw [eq,List.cons_append])).weaken (by omega)

def morePair := Prog.under (.put (sym false) ▷ₛ .under (.put (sym true)))
def lessAtom := Prog.under (.pop ▷ₛ .under (.put (sym false))) ▷ₛ carryAtom
def node (a : Symbol) := if bit a then morePair else lessAtom
def advance := Prog.swap ▷ₛ .read node ▷ₛ .swap

theorem pair_eq (r z y : Strip) (s : Pile) :
    Fast advance (r::(sym true::z)::y::s)
      ((sym false::r)::z::(sym true::y)::s) 12 := by
  have q := Fast.put (sym false) r (y::s) ≫ₛ (Fast.put (sym true) y s).under _
  exact Fast.swap _ _ _ ≫ₛ Fast.read node (sym true) (q.under z) ≫ₛ Fast.swap _ _ _

theorem atom_eq (r x z y : Strip) (s : Pile) :
    Fast advance ((sym false::r)::(sym false::(mark x++z))::y::s)
      (r::z::((mark x).reverse++(sym false::y))::s) (11*x.length+20) := by
  have q := Fast.pop (sym false) r (y::s) ≫ₛ (Fast.put (sym false) y s).under _
  have a := Fast.swap _ _ _ ≫ₛ Fast.read node (sym false)
    (q.under _ ≫ₛ carry_eq x _ z r s) ≫ₛ Fast.swap _ _ _
  exact a.weaken (by omega)

theorem parse (a : Data) (k : ℕ) (z y : Strip)
    (h : Fast (.loop nonempty advance) (unary k::z::((wire a).reverse++y)::s) t i) :
    Fast (.loop nonempty advance) (unary (k+1)::(wire a++z)::y::s) t (24*(wire a).length+i) := by
  induction a generalizing k z y i with
  | n n =>
    simp only [wire,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] at h ⊢
    rw [unary_succ]
    exact ((atom_eq _ _ _ _ _).more h rfl rfl).weaken (by rw [List.length_cons,mark_len];omega)
  | pair a b ha hb =>
    simp only [wire,List.reverse_cons,List.reverse_append,List.append_assoc,
      List.cons_append,List.nil_append] at h ⊢
    have right := hb k z ((wire a).reverse++(sym true::y)) h
    have left := ha (k+1) (wire b++z) (sym true::y) right
    have u := pair_eq (unary (k+1)) (wire a++(wire b++z)) y s
    rw [←unary_succ] at u
    have v : nonempty (unary (k+1)).head?=true := by rw [unary_succ];rfl
    exact (u.more left v rfl).weaken (by rw [List.length_cons,List.length_append];omega)

def splitWire := Prog.under .start ▷ₛ .repeatBits (sym false) 1 ▷ₛ .loop nonempty advance ▷ₛ
  .finish ▷ₛ .swap ▷ₛ .rev

theorem split_eq (a : Data) (z : Strip) (s : Pile) :
    Fast splitWire ((wire a++z)::s) (wire a::z::s) (30*(wire a).length+24) := by
  have h := parse (s:=s) a 0 z [] (Fast.stop (x:=unary 0) (g:=nonempty) rfl _ _)
  have q := (Fast.start s).under _ ≫ₛ Fast.repeatBits (sym false) _ 1 ≫ₛ h ≫ₛ
    Fast.finish _ ≫ₛ Fast.swap _ _ _ ≫ₛ Fast.rev _ _
  exact (q.equal (by simp)).weaken (by simp only [List.append_nil,List.length_reverse];omega)

end ECDLP.BitStacks

