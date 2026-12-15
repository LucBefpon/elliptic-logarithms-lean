import Review.formal.BitPrimitive

/-!
# A binary prefix code for the complete tree
A pair has one leading 1 and two consecutive child codes. An integer
starts with 0, has a 1 before every binary digit and ends with 0.
There is no padding on the magnitude. No side table is needed.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM

def mark : Strip → Strip
  | [] => [sym false]
  | b::x => sym true::b::mark x

def wire : Data → Strip
  | .n a => sym false::mark (num a)
  | .pair u v => sym true::(wire u ++ wire v)

theorem mark_len (x : Strip) : (mark x).length = 2*x.length+1 := by
  induction x <;> simp_all only [mark,List.length_cons,List.length_nil]; omega

theorem wire_len (u : Data) : (wire u).length ≤ 2*u.size := by
  induction u with
  | n a =>
    rw [wire,List.length_cons,mark_len,Data.size_n]
    have := num_len a
    omega
  | pair a b ha hb =>
    rw [wire,List.length_cons,List.length_append,Data.size_pair]
    omega

theorem mark_prefix {x y a b : Strip} (h : mark x++a=mark y++b) : x=y ∧ a=b := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons c y =>
      have e : false=true := congrArg bit (List.cons.inj h).1
      contradiction
  | cons c x ih =>
    cases y with
    | nil =>
      have e : true=false := congrArg bit (List.cons.inj h).1
      contradiction
    | cons d y =>
      obtain ⟨rfl,g⟩ := List.cons.inj (List.cons.inj h).2
      obtain ⟨rfl,rfl⟩ := ih g
      exact ⟨rfl,rfl⟩

theorem wire_prefix {x y : Data} {a b : Strip} (h : wire x++a=wire y++b) : x=y ∧ a=b := by
  induction x generalizing y a b with
  | n x =>
    cases y with
    | n y =>
      obtain ⟨r,e⟩ := mark_prefix (List.cons.inj h).2
      exact ⟨congrArg Data.n (num_injective r),e⟩
    | pair u v =>
      have e : false=true := congrArg bit (List.cons.inj h).1
      contradiction
  | pair u v l r =>
    cases y with
    | n y =>
      have e : true=false := congrArg bit (List.cons.inj h).1
      contradiction
    | pair x y =>
      simp only [wire,List.cons_append,List.append_assoc,List.cons.injEq,true_and] at h
      obtain ⟨rfl,q⟩ := l h
      obtain ⟨rfl,rfl⟩ := r q
      exact ⟨rfl,rfl⟩

theorem wire_injective : Function.Injective wire :=
  fun _ _ h => (wire_prefix (a:=[]) (b:=[]) (by simpa only [List.append_nil] using h)).1

def binaryWord (x : Data) := (wire x).map bit

theorem binary_wire (x : Data) : (binaryWord x).map sym = wire x := by
  have q (n : ℕ) : ((mark (num n)).map bit).map sym = mark (num n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases z : n=0
      · rw [z,num_zero];rfl
      rw [num_cons z,mark]
      simp only [List.map_cons,bit_sym,ih _ (show n/2<n by omega)]
  unfold binaryWord
  induction x with
  | n n => simp only [wire,List.map_cons,bit_sym,q]
  | pair u v l r => simp only [wire,List.map_cons,List.map_append,bit_sym,l,r]

theorem binary_injective : Function.Injective binaryWord := by
  intro x y h
  apply wire_injective
  rw [←binary_wire x,h,binary_wire]

theorem binary_length (x : Data) : (binaryWord x).length ≤ 2*x.size := by
  rw [binaryWord,List.length_map]
  exact wire_len x

end ECDLP.BitStacks

