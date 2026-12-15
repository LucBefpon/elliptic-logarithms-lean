import Review.formal.BitParser

/-!
# Structural primitives on one encoded tree
All programs clean their scratch stacks on return. Ill-shaped inputs to
arithmetic or projections have exactly the defaults in the specification.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM

def Prog.test (g : Option Symbol → Bool) (p q : Prog) :=
  Prog.peek fun a => if g a then p else q

theorem Fast.yes (h : Fast p (x::s) t i) (g : Option Symbol → Bool) (q : Prog)
    (v : g x.head?=true) : Fast (.test g p q) (x::s) t (i+1) := by
  apply Fast.peek
  rw [ite_eq_left v]
  exact h

theorem Fast.no (h : Fast q (x::s) t i) (g : Option Symbol → Bool) (p : Prog)
    (v : g x.head?=false) : Fast (.test g p q) (x::s) t (i+1) := by
  apply Fast.peek
  rw [v,ite_eq_right (by decide)]
  exact h

def split := Prog.test on (.pop ▷ₛ splitWire)
  (.erase ▷ₛ literal (wire (.n 0)) ▷ₛ literal (wire (.n 0)))
def takeNum := Prog.test on (.erase ▷ₛ .start) decode
def replace (n : ℕ) := Prog.erase ▷ₛ literal (wire (.n n))
def getTag := Prog.test on (replace 1) (replace 0)
def left := split ▷ₛ .under .erase
def right := split ▷ₛ .erase
def merge := Prog.append ▷ₛ .put (sym true)

theorem split_spec (x : Data) (s : Pile) :
    Fast split (wire x::s) (wire x.first::wire x.second::s) (64*(x.size+1)) := by
  cases x with
  | n n =>
    have z := Fast.erase (wire (.n n)) s ≫ₛ literal_eq (wire (.n 0)) s ≫ₛ literal_eq (wire (.n 0)) _
    have h := wire_len (.n n)
    have a : (wire (.n 0)).length=2 := by rw [wire,num_zero];rfl
    have k : on (wire (.n n)).head?=false := rfl
    exact (z.no on _ k).weaken (by omega)
  | pair x y =>
    have z := Fast.pop (sym true) (wire x++wire y) s ≫ₛ split_eq x (wire y) s
    have u := wire_len x
    exact (z.yes on _ rfl).weaken (by rw [Data.size_pair];omega)

theorem takeNum_spec (x : Data) (s : Pile) :
    Fast takeNum (wire x::s) (num x.num::s) (24*(x.size+1)) := by
  cases x with
  | n n =>
    have a := num_len n
    exact ((decode_eq n s).no on _ rfl).weaken (by rw [Data.size_n];omega)
  | pair x y =>
    have a := wire_len (.pair x y)
    have q := (Fast.erase (wire (.pair x y)) s ≫ₛ Fast.start s).yes on decode rfl
    exact (q.equal (by simp [Data.num])).weaken (by omega)

theorem replace_spec (x : Data) (n : ℕ) (s : Pile) :
    Fast (replace n) (wire x::s) (wire (.n n)::s) (16*(x.size+(Data.n n).size+1)) := by
  have a := wire_len x
  have b := wire_len (.n n)
  exact (Fast.erase _ _ ≫ₛ literal_eq _ _).weaken (by omega)

theorem tag_spec (x : Data) (s : Pile) :
    Fast getTag (wire x::s) (wire (.n x.tag)::s) (64*(x.size+1)) := by
  cases x with
  | n x =>
    exact ((replace_spec (.n x) 0 s).no on _ rfl).weaken
      (by rw [show (Data.n 0).size=2 from rfl];omega)
  | pair a b =>
    exact ((replace_spec (.pair a b) 1 s).yes on _ rfl).weaken
      (by rw [show (Data.n 1).size=2 from rfl];omega)

theorem sub_sizes (x : Data) : x.first.size ≤ x.size ∧ x.second.size ≤ x.size := by
  cases x with
  | n n =>
    change 2 ≤ n.log2+1+1 ∧ 2 ≤ n.log2+1+1
    omega
  | pair a b => simp only [Data.first_pair,Data.second_pair,Data.size_pair];omega

theorem num_size (x : Data) : (num x.num).length ≤ x.size := by
  cases x with
  | n n => exact (num_len n).trans (Nat.le_succ _)
  | pair a b => simp [Data.num]

theorem left_eq (x : Data) (s : Pile) :
    Fast left (wire x::s) (wire x.first::s) (80*(x.size+1)) := by
  have q := wire_len x.second
  have v := sub_sizes x
  exact (split_spec x s ≫ₛ (Fast.erase _ _).under _).weaken (by omega)

theorem right_eq (x : Data) (s : Pile) :
    Fast right (wire x::s) (wire x.second::s) (80*(x.size+1)) := by
  have q := wire_len x.first
  have v := sub_sizes x
  exact (split_spec x s ≫ₛ Fast.erase _ _).weaken (by omega)

theorem merge_eq (x y : Data) (s : Pile) :
    Fast merge (wire x::wire y::s) (wire (.pair x y)::s) (24*x.size+12) := by
  have q := wire_len x
  exact (Fast.append _ _ _ ≫ₛ Fast.put _ _ _).weaken (by omega)

end ECDLP.BitStacks

