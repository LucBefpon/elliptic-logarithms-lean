import Review.formal.TateScalarInverse
import Review.formal.TateExecTensor

/-!
# Uniform generation of the finite coefficient reversion formula

The input to the generator is a bivariate stream of scalar instructions.
The unknown root, its coefficients, and the semantic polynomial rings
occur only in the theorem identifying the generated schedules.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
variable {K : Type} [Field K] {H n : ℕ}

namespace Grid

def geometricAt (H : ℕ) (x : Code K) : Code K :=
  .loop false (H+1) fun i => .unary (.pow i) x

def reciprocalAt (H : ℕ) (a : Stream K) (b : Code K) (x : K) : Code K :=
  let d := Stream.value H (fun j => a (j+1)) x
  .binary .mul b (geometricAt H (.binary .sub (.read 1) (.binary .mul b d)))

def moment (q H : ℕ) (a : Stream K) (b : Code K) (g : K → Code K) : Code K :=
  .loop false (H+1) fun j =>
    let l := Code.unary (.pow j) (.unary .neg (a 0))
    let r := Stream.extract q (fun x =>
      .binary .mul (g x) (.unary (.pow j) (reciprocalAt H a b x))) j
    .binary .mul l r

def sampled (q H : ℕ) (a : Stream K) (b : Code K) : Code K :=
  let l := moment q H a b Code.read
  let r := moment q H a b (fun _ => .read 1)
  .binary .mul l (geometricAt H (.binary .sub (.read 1) r))

def revert (q H : ℕ) (a : Grid K) (b : Stream K) : Stream K :=
  Stream.low H fun j => Stream.extract q
    (fun x => sampled q H (fun k => Stream.value H (a k) x) (Stream.value H b x)) j

def argument (q H : ℕ) (a : Grid K) : Stream K :=
  revert q H a (Stream.inv q H (a 1))

end Grid

variable [Fintype K] [DecidableEq K] (room : Room K H) {F : Jet (Jet K H) H} {i : Jet K H}

@[simp] theorem get_revert (a : Tensor K H n F) (b : View K H n i) :
    get (a.revert room b) = Grid.revert (Fintype.card K) H (box a) (get b) := by
  funext j
  unfold get Tensor.revert View.low Grid.revert Stream.low
  split_ifs <;> rfl

@[simp] theorem get_argument (a : Tensor K H n F) :
    get (a.argument room) = Grid.argument (Fintype.card K) H (box a) := by
  unfold Tensor.argument Grid.argument
  erw [get_revert,box_up,get_inv]
  rfl

end ECDLP.Tate.Schedule.Exec
