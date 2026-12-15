import Review.formal.TateView
import Review.formal.TateExecLoop

/-!
# Removing semantic indices from single-jet instructions

These generators take only field values, lengths and input instruction
functions. The proofs identify the resulting *instruction trees*, thus
transferring all cost counters together with the scalar result.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
variable {K : Type} [Field K] {H m n l : ℕ}

abbrev Stream (K : Type) [Field K] := ℕ → Code K

namespace Stream
def low (H : ℕ) (a : Stream K) : Stream K :=
  fun j => if j ≤ H then a j else .read 0

def C (H : ℕ) (a : Code K) : Stream K :=
  low H fun j => if j=0 then a else .read 0

def lit (H : ℕ) (r : K) : Stream K := C H (.read r)

def X (H : ℕ) : Stream K :=
  low H fun j => if 1=j then .read 1 else .read 0

def tail (H : ℕ) (a : Stream K) : Stream K := low H fun j => a (j+1)

def neg (H : ℕ) (a : Stream K) : Stream K := low H fun j => .unary .neg (a j)
def add (H : ℕ) (a b : Stream K) : Stream K := low H fun j => .binary .add (a j) (b j)
def sub (H : ℕ) (a b : Stream K) : Stream K := low H fun j => .binary .sub (a j) (b j)
def mul (H : ℕ) (a b : Stream K) : Stream K :=
  low H fun j => .loop false (j+1) fun i => .binary .mul (a i) (b (j-i))

def sum (H l : ℕ) (f : Fin l → Stream K) : Stream K :=
  low H fun j => .loop false l fun i => f i j

def scan (H : ℕ) (f : Kˣ → Stream K) : Stream K :=
  low H fun j => .scan fun i => f i j

def value (H : ℕ) (a : Stream K) (u : K) : Code K :=
  .loop false (H+1) fun i => .binary .mul (a i) (.unary (.pow i) (.read u))

def extract (q : ℕ) (f : K → Code K) (j : ℕ) : Code K :=
  .unary .neg (.scan fun u => .binary .mul (.unary (.pow (q-1-j)) (.read u)) (f u))

def prod (q H l : ℕ) (f : Fin l → Stream K) : Stream K :=
  low H fun j => extract q (fun u => .loop true l fun i => value H (f i) u) j

def pow (q H : ℕ) (a : Stream K) (l : ℕ) : Stream K := prod q H l fun _ => a

def geometric (q H : ℕ) (a : Stream K) : Stream K :=
  sum H (H+1) fun i => pow q H a i

def inv (q H : ℕ) (a : Stream K) : Stream K :=
  let b := C H (.unary .inv (a 0))
  mul H b (geometric q H (sub H (lit H 1) (mul H b a)))

end Stream

variable [Fintype K] [DecidableEq K] {x y : Jet K H} {r : K}

def get (a : View K H n x) : Stream K := fun j => (a j).code

@[simp] theorem get_cast (h : x=y) (a : View K H n x) :
    get (View.cast h a) = get a := rfl

@[simp] theorem get_up (a : View K H n x) (h : n≤m) : get (a.up h) = get a := rfl

theorem mpr_code {x y : K} (h : x=y) {h' : Scalar K n x=Scalar K n y} {a : Scalar K n y} {c : Code K}
    (u : a.code=c) : (Eq.mpr h' a).code = c := by subst y; exact u

@[simp] theorem get_C (a : Scalar K n r) :
    get (View.C (H:=H) a) = Stream.C H a.code := by
  funext j
  unfold get View.C View.low Stream.C Stream.low
  split_ifs with hj
  · dsimp only
    apply mpr_code (Series.constant _ hj)
    split_ifs with hz
    · apply mpr_code (ite_eq_left hz); rfl
    apply mpr_code (ite_eq_right hz); rfl
  rfl

@[simp] theorem get_lit (r : K) : get (View.lit (H:=H) r) = Stream.lit H r := get_C _

@[simp] theorem get_X :
    get (View.X (K:=K) (H:=H)) = Stream.X H := by
  funext j
  unfold get View.X View.low Stream.X Stream.low
  split_ifs with hj
  · dsimp only
    apply mpr_code (Series.variableX hj)
    split_ifs with hz
    · apply mpr_code (ite_eq_left hz); rfl
    apply mpr_code (ite_eq_right hz); rfl
  rfl

@[simp] theorem get_one : get (View.one (K:=K) (H:=H)) = Stream.lit H 1 := get_lit _
@[simp] theorem get_zero : get (View.zero (K:=K) (H:=H)) = Stream.lit H 0 := get_lit _

@[simp] theorem get_tail (a : View K H n x) : get a.tail = Stream.tail H (get a) := by
  funext j
  unfold get View.tail View.low Stream.tail Stream.low
  split_ifs with hj
  · dsimp only
    apply mpr_code (show Jet.coeff (Path.tail x) j=Jet.coeff _ j by rfl)
    apply mpr_code (Jet.coeff_mk _ hj)
    apply mpr_code (Polynomial.coeff_divX)
    rfl
  rfl

@[simp] theorem get_neg (a : View K H n x) : get a.neg = Stream.neg H (get a) := by
  funext j
  unfold get View.neg View.low Stream.neg Stream.low
  split_ifs <;> rfl

@[simp] theorem get_add (a : View K H n x) (b : View K H m y) :
    get (a.add b) = Stream.add H (get a) (get b) := by
  funext j
  unfold get View.add View.low Stream.add Stream.low
  split_ifs <;> rfl

@[simp] theorem get_sub (a : View K H n x) (b : View K H m y) :
    get (a.sub b) = Stream.sub H (get a) (get b) := by
  funext j
  unfold get View.sub View.low Stream.sub Stream.low
  split_ifs <;> rfl

variable (room : Room K H)

@[simp] theorem get_mul (a : View K H n x) (b : View K H m y) :
    get (a.mul room b) = Stream.mul H (get a) (get b) := by
  funext j
  unfold get View.mul View.low Stream.mul Stream.low
  split_ifs <;> rfl

@[simp] theorem get_sum {f : ℕ → Jet K H} (h : l ≤ Fintype.card K)
    (a : ∀ i, i<l → View K H n (f i)) :
    get (View.sum h a) = Stream.sum H l (fun i => get (a i i.isLt)) := by
  funext j
  unfold get View.sum View.low Stream.sum Stream.low
  split_ifs <;> rfl

@[simp] theorem get_scan {f : Kˣ → Jet K H} (a : ∀ i, View K H n (f i)) :
    get (View.scan a) = Stream.scan H (fun i => get (a i)) := by
  funext j
  unfold get View.scan View.low Stream.scan Stream.low
  split_ifs <;> rfl

@[simp] theorem get_value (a : View K H n x) (u : K) :
    (a.value room u).code = Stream.value H (get a) u := rfl

@[simp] theorem get_prod {f : ℕ → Jet K H} (h : l≤H+4)
    (a : ∀ i, i<l → View K H n (f i)) :
    get (View.product room h a) = Stream.prod (Fintype.card K) H l (fun i => get (a i i.isLt)) := by
  funext j
  unfold get View.product View.low Stream.prod Stream.low
  split_ifs with hj
  · dsimp only
    apply mpr_code (Series.product (RingHom.id K) room _ h hj)
    rfl
  rfl

@[simp] theorem get_pow (a : View K H n x) (h : l≤H+4) :
    get (a.pow room h) = Stream.pow (Fintype.card K) H (get a) l :=
  get_prod room h (f:=fun _ => x) (fun _ _ => a)

@[simp] theorem get_geo (a : View K H n x) :
    get (a.geometric room) = Stream.geometric (Fintype.card K) H (get a) := by
  unfold View.geometric Stream.geometric
  erw [get_sum]
  congr 1
  funext i
  exact get_pow room a _

@[simp] theorem get_inv (a : View K H n x) :
    get (a.inv room) = Stream.inv (Fintype.card K) H (get a) := by
  unfold View.inv Stream.inv
  dsimp only
  erw [get_up,get_mul,get_C,get_geo,get_sub,get_one,get_mul,get_C]
  rfl

@[simp] theorem get_inverse (a : View K H n x) (h : x*y=1) :
    get (a.inverse room h) = Stream.inv (Fintype.card K) H (get a) := get_inv room a

end ECDLP.Tate.Schedule.Exec
