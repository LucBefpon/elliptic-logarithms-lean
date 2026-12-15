import Review.formal.GroupWorkBlock

/-!
Ring expressions used by the auxiliary test. Leaves refer to already
materialized values or the constants zero and one. Every other operation
has the price of its supplied ring implementation and a control charge.
-/
namespace ECDLP.GroupReduction.Work

inductive Formula (R : Type*) where
  | ref : R → Formula R
  | zero : Formula R
  | one : Formula R
  | neg : Formula R → Formula R
  | add : Formula R → Formula R → Formula R
  | sub : Formula R → Formula R → Formula R
  | mul : Formula R → Formula R → Formula R

namespace Formula
variable {R : Type*}

instance : Neg (Formula R) := ⟨neg⟩
instance : Add (Formula R) := ⟨add⟩
instance : Sub (Formula R) := ⟨sub⟩
instance : Mul (Formula R) := ⟨mul⟩
instance : OfNat (Formula R) 0 := ⟨zero⟩
instance : OfNat (Formula R) 1 := ⟨one⟩
instance : OfNat (Formula R) 2 := ⟨one+one⟩
instance : OfNat (Formula R) 3 := ⟨one+one+one⟩
instance : OfNat (Formula R) 4 := ⟨one+one+one+one⟩

def nodes : Formula R → ℕ
  | .ref _ | .zero | .one => 1
  | .neg x => x.nodes+1
  | .add x y | .sub x y | .mul x y => x.nodes+y.nodes+1

def run (E : Engine R) : Formula R → Bill R
  | .ref x => .atom x 1
  | .zero => E.zero.pay 4
  | .one => E.one.pay 4
  | .neg x => ((x.run E).next E.neg).pay 4
  | .add x y => ((x.run E).next fun a => (y.run E).next (E.add a)).pay 4
  | .sub x y => ((x.run E).next fun a => (y.run E).next (E.sub a)).pay 4
  | .mul x y => ((x.run E).next fun a => (y.run E).next (E.mul a)).pay 4

@[simp] lemma nodes_ref (x : R) : nodes (ref x) = 1 := rfl
@[simp] lemma nodes_zero : nodes (0 : Formula R) = 1 := rfl
@[simp] lemma nodes_one : nodes (1 : Formula R) = 1 := rfl
@[simp] lemma nodes_two : nodes (2 : Formula R) = 3 := rfl
@[simp] lemma nodes_three : nodes (3 : Formula R) = 5 := rfl
@[simp] lemma nodes_four : nodes (4 : Formula R) = 7 := rfl
@[simp] lemma nodes_neg (x : Formula R) : nodes (-x) = x.nodes+1 := rfl
@[simp] lemma nodes_add (x y : Formula R) : nodes (x+y) = x.nodes+y.nodes+1 := rfl
@[simp] lemma nodes_sub (x y : Formula R) : nodes (x-y) = x.nodes+y.nodes+1 := rfl
@[simp] lemma nodes_mul (x y : Formula R) : nodes (x*y) = x.nodes+y.nodes+1 := rfl

variable [CommRing R] {a m : ℕ} {E : Engine R}

def value : Formula R → R
  | .ref x => x
  | .zero => 0
  | .one => 1
  | .neg x => -x.value
  | .add x y => x.value+y.value
  | .sub x y => x.value-y.value
  | .mul x y => x.value*y.value

@[simp] lemma value_ref (x : R) : value (ref x) = x := rfl
@[simp] lemma value_zero : value (0 : Formula R) = 0 := rfl
@[simp] lemma value_one : value (1 : Formula R) = 1 := rfl
@[simp] lemma value_two : value (2 : Formula R) = 2 := by change (1:R)+1=2; ring
@[simp] lemma value_three : value (3 : Formula R) = 3 := by change (1:R)+1+1=3; ring
@[simp] lemma value_four : value (4 : Formula R) = 4 := by change (1:R)+1+1+1=4; ring
@[simp] lemma value_neg (x : Formula R) : value (-x) = -x.value := rfl
@[simp] lemma value_add (x y : Formula R) : value (x+y) = x.value+y.value := rfl
@[simp] lemma value_sub (x y : Formula R) : value (x-y) = x.value-y.value := rfl
@[simp] lemma value_mul (x y : Formula R) : value (x*y) = x.value*y.value := rfl

lemma run_bound (price : Prices E a m) (x : Formula R) :
    Within (x.run E) x.value (x.nodes*(m+4)) := by
  have le := price.le
  induction x with
  | ref x =>
    rw [run,value,nodes]
    exact (Within.atom ..).weaken (by omega)
  | zero | one =>
    rw [run,value,nodes]
    first | exact (price.zero.pay _).weaken (by omega)
          | exact (price.one.pay _).weaken (by omega)
  | neg x ih =>
    rw [run,value,nodes,Nat.succ_mul x.nodes]
    exact ((Within.next ih (price.neg _)).pay _).weaken (by omega)
  | add x y hx hy =>
    rw [run,value,nodes,Nat.succ_mul (x.nodes+y.nodes),Nat.add_mul]
    exact ((Within.next hx (Within.next hy (price.add ..))).pay _).weaken (by omega)
  | sub x y hx hy =>
    rw [run,value,nodes,Nat.succ_mul (x.nodes+y.nodes),Nat.add_mul]
    exact ((Within.next hx (Within.next hy (price.sub ..))).pay _).weaken (by omega)
  | mul x y hx hy =>
    rw [run,value,nodes,Nat.succ_mul (x.nodes+y.nodes),Nat.add_mul]
    exact ((Within.next hx (Within.next hy (price.mul ..))).pay _).weaken (by omega)

lemma bound (price : Prices E a m) (x : Formula R) {target : R} {n : ℕ}
    (eq : x.value = target) (cap : x.nodes ≤ n) :
    Within (x.run E) target (n*(m+4)) :=
  ((run_bound price x).result eq).weaken (Nat.mul_le_mul_right _ cap)

end Formula
end ECDLP.GroupReduction.Work
