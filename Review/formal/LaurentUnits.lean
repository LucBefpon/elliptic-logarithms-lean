import Review.formal.LaurentLimit
import Review.formal.TateModel

/-!
# Separating the uniformizer from the units

The unit attached to the nome is the jet q/t. It occurs as an additional
unit input with the same exponent as t. At the endpoints of the box no
division by a theta value occurs.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open ECDLP.Tate Finset
noncomputable section
variable {I R K : Type} [CommRing R] [Field K] {H : ℕ}

def parityChar (R : Type) [CommRing R] : Tate.Char R :=
  ⟨eps,eps_zero,parity⟩

theorem pow_char (x : Tate.Char R) (i : ℤ) : (x.asUnit^i : Rˣ).val = x i := by
  have t : Tate.Char.powers x.asUnit = x := Tate.Char.eq_one_value
    ((Tate.Char.powers_one x.asUnit).trans rfl)
  exact congrArg (fun z : Tate.Char R => z i) t

structure Inputs (I K : Type) [Field K] (H : ℕ) where
  units : Key I → (Jet K H)ˣ
  c : Jet K H
  r : Jet K H

def inputs (p : Path.Stage K H) (U : I → Tate.Char (Jet K H)) (X : I → I → Tate.Char (Jet K H)) :
    Inputs I K H where
  units
    | .inl false => p.unit_nome.unit
    | .inl true => (parityChar _).asUnit
    | .inr (.inl i) => (U i).asUnit
    | .inr (.inr (i,j)) => (X i j).asUnit
  c := p.t.c
  r := p.r

variable [Fintype I]

def value (V : Inputs I K H) (e : Word I) :=
  (Jet.X:Jet K H)^(order e).toNat * ∏ i, (V.units i ^ (e i) : (Jet K H)ˣ).val

theorem value_eq (p : Path.Stage K H) (U : I → Tate.Char (Jet K H))
    (X : I → I → Tate.Char (Jet K H)) {e : Word I} (h : integral e) :
    value (inputs p U X) e = (datum p.t U X).term e := by
  have ht : ((p.unit_nome.unit)^(e (.inl false)) : (Jet K H)ˣ).val =
      (Path.tail p.t.q)^(order e).toNat := by
    rw [show e (.inl false) = (((order e).toNat : ℕ):ℤ) from (Int.toNat_of_nonneg h).symm,
      zpow_natCast, Units.val_pow_eq_pow_val,p.unit_nome.unit_spec]
  rw [value,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_bool,
    Fintype.prod_prod_type]
  simp only [inputs,pow_char,ht,Values.term,datum]
  change Jet.X^(order e).toNat * (eps (e (.inl true)) * _ * _) = _
  conv_rhs => rw [p.split_nome.1,mul_pow]
  ring

theorem key_card (I : Type) [Fintype I] :
    Fintype.card (Key I) = 2+(Fintype.card I + Fintype.card I * Fintype.card I) := by
  simp [Key]

end
end ECDLP.Laurent
