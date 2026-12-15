import Review.formal.TateTensor
import Review.formal.TateExecView

/-!
# Executable schedules for the two-variable jet
Every fold body receives a single index. Constants, products and inverses
compile to the same scalar instructions as the certified two-variable view.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
variable {K : Type} [Field K] {H m n l : ℕ}

abbrev Grid (K : Type) [Field K] := ℕ → Stream K

namespace Grid
def low (H : ℕ) (a : Grid K) : Grid K :=
  fun j => if j ≤ H then a j else Stream.lit H 0

def C (H : ℕ) (a : Stream K) : Grid K :=
  low H fun j => if j=0 then a else Stream.lit H 0

def lit (H : ℕ) (r : K) : Grid K := C H (Stream.lit H r)

def X (H : ℕ) : Grid K :=
  low H fun j => if 1=j then Stream.lit H 1 else Stream.lit H 0

def neg (H : ℕ) (a : Grid K) : Grid K := low H fun j => Stream.neg H (a j)
def add (H : ℕ) (a b : Grid K) : Grid K := low H fun j => Stream.add H (a j) (b j)
def sub (H : ℕ) (a b : Grid K) : Grid K := low H fun j => Stream.sub H (a j) (b j)
def mul (H : ℕ) (a b : Grid K) : Grid K :=
  low H fun j => Stream.sum H (j+1) fun i => Stream.mul H (a i) (b (j-i))

def sum (H l : ℕ) (f : Fin l → Grid K) : Grid K :=
  low H fun j => Stream.sum H l fun i => f i j

def value (H : ℕ) (a : Grid K) (u : K) : Stream K :=
  Stream.sum H (H+1) fun i =>
    Stream.mul H (a i) (Stream.C H (.unary (.pow i) (.read u)))

def recover (q H : ℕ) (f : K → Stream K) (j : ℕ) : Stream K :=
  Stream.neg H <| Stream.scan H fun u =>
    Stream.mul H (Stream.C H (.unary (.pow (q-1-j)) (.read u))) (f u)

def prod (q H l : ℕ) (f : Fin l → Grid K) : Grid K :=
  low H fun j => recover q H (fun u => Stream.prod q H l fun i => value H (f i) u) j

def pow (q H : ℕ) (a : Grid K) (l : ℕ) : Grid K := prod q H l fun _ => a

def geometric (q H : ℕ) (a : Grid K) : Grid K :=
  sum H (H+1) fun i => pow q H a i

def inv (q H : ℕ) (a : Grid K) : Grid K :=
  let b := C H (Stream.inv q H (a 0))
  mul H b (geometric q H (sub H (lit H 1) (mul H b a)))

end Grid

variable [Fintype K] [DecidableEq K] {x y : Jet (Jet K H) H} {r : Jet K H}
local instance : Nontrivial (Jet K H) := Series.nontrivial

def box (a : Tensor K H n x) : Grid K := fun i j => (a i j).code

theorem box_apply (a : Tensor K H n x) (i : ℕ) : box a i = get (a i) := rfl

@[simp] theorem box_cast (h : x=y) (a : Tensor K H n x) :
    box (Tensor.cast h a) = box a := rfl

@[simp] theorem box_up (a : Tensor K H n x) (h : n≤m) : box (a.up h) = box a := rfl

theorem mpr_get {x y : Jet K H} (h : x=y) {h' : View K H n x=View K H n y}
    {a : View K H n y} {c : Stream K} (u : get a=c) : get (Eq.mpr h' a) = c := by
  subst y; exact u

@[simp] theorem box_C (a : View K H n r) : box (Tensor.C a) = Grid.C H (get a) := by
  funext j
  rw [box_apply]
  unfold Tensor.C Tensor.low Grid.C Grid.low
  split_ifs with hj
  · dsimp only
    apply mpr_get (Series.constant _ hj)
    split_ifs with hz
    · apply mpr_get (ite_eq_left hz); rfl
    apply mpr_get (ite_eq_right hz); exact get_zero
  exact get_zero

@[simp] theorem box_X : box (Tensor.X (K:=K) (H:=H)) = Grid.X H := by
  funext j
  rw [box_apply]
  unfold Tensor.X Tensor.low Grid.X Grid.low
  split_ifs with hj
  · dsimp only
    apply mpr_get (Series.variableX hj)
    split_ifs with hz
    · apply mpr_get (ite_eq_left hz); exact get_one
    apply mpr_get (ite_eq_right hz); exact get_zero
  exact get_zero

@[simp] theorem box_one : box (Tensor.one (K:=K) (H:=H)) = Grid.lit H 1 := by
  unfold Tensor.one Grid.lit
  erw [box_cast,box_C,get_one]

@[simp] theorem box_neg (a : Tensor K H n x) : box a.neg = Grid.neg H (box a) := by
  funext j
  rw [box_apply]
  unfold Tensor.neg Tensor.low Grid.neg Grid.low
  split_ifs
  · exact get_neg _
  exact get_zero

@[simp] theorem box_add (a : Tensor K H n x) (b : Tensor K H m y) :
    box (a.add b) = Grid.add H (box a) (box b) := by
  funext j
  rw [box_apply]
  unfold Tensor.add Tensor.low Grid.add Grid.low
  split_ifs
  · exact get_add _ _
  exact get_zero

@[simp] theorem box_sub (a : Tensor K H n x) (b : Tensor K H m y) :
    box (a.sub b) = Grid.sub H (box a) (box b) := by
  funext j
  rw [box_apply]
  unfold Tensor.sub Tensor.low Grid.sub Grid.low
  split_ifs
  · exact get_sub _ _
  exact get_zero

variable (room : Room K H)

@[simp] theorem box_mul (a : Tensor K H n x) (b : Tensor K H m y) :
    box (a.mul room b) = Grid.mul H (box a) (box b) := by
  funext j
  rw [box_apply]
  unfold Tensor.mul Tensor.low Grid.mul Grid.low
  split_ifs
  · dsimp only
    erw [get_cast,get_sum]
    congr 1
    funext i
    exact get_mul room _ _
  exact get_zero

@[simp] theorem box_sum {f : ℕ → Jet (Jet K H) H} (h : l ≤ Fintype.card K)
    (a : ∀ i, i<l → Tensor K H n (f i)) :
    box (Tensor.sum h a) = Grid.sum H l (fun i => box (a i i.isLt)) := by
  funext j
  rw [box_apply]
  unfold Tensor.sum Tensor.low Grid.sum Grid.low
  split_ifs
  · dsimp only
    erw [get_cast,get_sum]
    rfl
  exact get_zero

@[simp] theorem box_value (a : Tensor K H n x) (u : K) :
    get (a.value room u) = Grid.value H (box a) u := by
  unfold Tensor.value Grid.value
  erw [get_cast,get_sum]
  congr 1
  funext i
  erw [get_up,get_mul,get_cast,get_C] <;> rfl

@[simp] theorem box_recover {f : K → Jet K H} (a : ∀ u, View K H n (f u)) (j : ℕ) :
    get (Tensor.recover room a j) = Grid.recover (Fintype.card K) H (fun u => get (a u)) j := by
  unfold Tensor.recover Grid.recover
  dsimp only
  erw [get_neg,get_scan]
  congr 2
  funext i
  erw [get_up,get_mul,get_C]
  rfl

@[simp] theorem box_prod {f : ℕ → Jet (Jet K H) H} (h : l≤H+4)
    (a : ∀ i, i<l → Tensor K H n (f i)) :
    box (Tensor.product room h a) = Grid.prod (Fintype.card K) H l (fun i => box (a i i.isLt)) := by
  funext j
  rw [box_apply]
  unfold Tensor.product Tensor.low Grid.prod Grid.low
  split_ifs with hj
  · dsimp only
    apply mpr_get (Series.product Jet.C room _ h hj)
    erw [box_recover]
    congr 1
    funext u
    erw [get_prod]
    congr 1
    funext i
    exact box_value room _ _
  exact get_zero

@[simp] theorem box_pow (a : Tensor K H n x) (h : l≤H+4) :
    box (a.pow room h) = Grid.pow (Fintype.card K) H (box a) l :=
  box_prod room h (f:=fun _ => x) (fun _ _ => a)

@[simp] theorem box_geo (a : Tensor K H n x) :
    box (a.geometric room) = Grid.geometric (Fintype.card K) H (box a) := by
  unfold Tensor.geometric Grid.geometric
  erw [box_sum]
  congr 1
  funext i
  exact box_pow room a _

@[simp] theorem box_inv (a : Tensor K H n x) :
    box (a.inv room) = Grid.inv (Fintype.card K) H (box a) := by
  unfold Tensor.inv Grid.inv
  dsimp only
  erw [box_up,box_mul,box_C,get_inv,box_geo,box_sub,box_one,box_mul,box_C,get_inv]
  rfl

@[simp] theorem box_inverse (a : Tensor K H n x) (h : x*y=1) :
    box (a.inverse room h) = Grid.inv (Fintype.card K) H (box a) := box_inv room a

end ECDLP.Tate.Schedule.Exec
