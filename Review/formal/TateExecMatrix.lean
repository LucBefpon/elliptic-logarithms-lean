import Review.formal.TateAccess
import Review.formal.TateExecBranch

/-!
# Erasure for every output of the finite path
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open ECDLP.Clear
variable {I K : Type} [Field K] {H : ℕ}

namespace Sheet
variable (v : Sheet I K)

def single (i : I) :=
  let x := v.u.mul v.reciprocal (v.u.E2 v.H v.nome (v.argument i))
  v.u.mul (v.weightPath (v.data.c i)) (v.u.inv x)

def pair (i j : I) :=
  let x := v.u.mul v.reciprocal (v.u.E2 v.H v.nome (v.u.mul (v.argument i) (v.argument j)))
  v.u.mul (v.weightPath (v.data.cp i j)) (v.u.inv x)

variable [DecidableEq I] (rank : I → ℕ)

def matrix (i j : I) :=
  if i=j then v.single i
  else if rank i < rank j then v.u.mul (v.pair i j) (v.u.inv (v.u.mul (v.single i) (v.single j)))
  else v.u.lit 1

def access : Output I → Stream K
  | .env k => v.input k
  | .weight i => v.weight i
  | .argument i => v.argument i
  | .matrix i j => v.matrix rank i j
  | .unitNome => Stream.tail v.H v.nome
  | .c => v.u.c v.H v.nome
  | .r => v.reciprocal

end Sheet

variable [Fintype K] [DecidableEq K] {room : Room K H} {p : Path.Stage K H}
    {a : I → Path.Node K} [Fintype I] [DecidableEq I] (b : Branch room p a)
    (d : Curve.Data I K) (sign : I → Bool) (ha : Path.Independent a)
    (sym : ∀ i j, d.cp i j=d.cp j i)

theorem raw_single (i : I) :
    (simpleMap room).out (b.single d sign ha sym i) = (page b d sign).single i := by
  unfold Branch.single Sheet.single
  dsimp only
  erw [Forget.mul,raw_weightPath room p,Forget.inv,Forget.mul,raw_reciprocal,
    Forget.E2,raw_source,raw_argument]
  rfl

theorem raw_pair (i j : I) (ne : i≠j) :
    (simpleMap room).out (b.pair d sign ha sym i j ne) = (page b d sign).pair i j := by
  unfold Branch.pair Sheet.pair
  dsimp only
  refine forget_mpr rfl ?_
  refine forget_mpr ?_ ?_
  · rw [dite_eq_left ne]
  erw [Forget.mul,raw_weightPath room p,Forget.inv,Forget.mul,raw_reciprocal,
    Forget.E2,raw_source,Forget.times,raw_argument,raw_argument]
  rfl

variable (rank : I → ℕ)

theorem raw_matrix (i j : I) :
    (simpleMap room).out (b.matrix d sign ha sym rank i j) = (page b d sign).matrix rank i j := by
  unfold Branch.matrix Sheet.matrix
  dsimp only
  refine forget_mpr rfl ?_
  refine forget_mpr rfl ?_
  by_cases h : i=j
  · conv_rhs => rw [ite_eq_left h]
    rw [dite_eq_left h]
    refine forget_mpr ?_ ?_
    · rw [ite_eq_left h]
    refine forget_mpr ?_ ?_
    · rw [Char.powers_one]
    exact raw_single b d sign ha sym i
  conv_rhs => rw [ite_eq_right h]
  rw [dite_eq_right h]
  refine forget_mpr ?_ ?_
  · rw [ite_eq_right h]
  by_cases r : rank i < rank j
  · conv_rhs => rw [ite_eq_left r]
    rw [dite_eq_left r]
    refine forget_mpr ?_ ?_
    · rw [ite_eq_left r]
    refine forget_mpr ?_ ?_
    · rw [Char.powers_one]
    refine forget_mpr ?_ ?_
    · rw [div_eq_mul_inv]
    refine forget_mpr ?_ ?_
    · rw [Units.val_mul]
    erw [Forget.mul]
    refine congrArg₂ (page b d sign).u.mul (raw_pair b d sign ha sym i j h) ?_
    erw [Forget.inv,Forget.mul]
    exact congrArg (page b d sign).u.inv (congrArg₂ (page b d sign).u.mul
      (raw_single b d sign ha sym i) (raw_single b d sign ha sym j))
  conv_rhs => rw [ite_eq_right r]
  rw [dite_eq_right r]
  refine forget_mpr ?_ ?_
  · rw [ite_eq_right r]
  exact (simpleMap room).one

theorem raw_access (inj : Function.Injective rank) (k : Output I) :
    get (b.access d sign ha sym rank inj k) = (page b d sign).access rank k := by
  cases k with
  | env k => exact raw_input b d sign k
  | weight i => exact raw_weight b d sign i
  | argument i => exact raw_argument b d sign i
  | matrix i j => exact raw_matrix b d sign ha sym rank i j
  | unitNome => exact raw_unit b.toStart
  | c =>
    have a := (simpleMap room).normalization b.source
    have u : (simpleMap room).out b.source.nome = (project b.toStart).nome := raw_nome _
    rw [u] at a
    exact a
  | r => exact raw_reciprocal b.toStart

end ECDLP.Tate.Schedule.Exec
