import Review.formal.TateTransferRanges
import Review.formal.LaurentAssembly

/-!
# Scalar access to the positive and compensating representatives
The negative power is computed in the truncated ring before the
representative polynomial is evaluated at a label. This distinction
persists even at a label where a positive representative vanishes.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Transfer
noncomputable section
variable {K I : Type} [Field K] [Fintype K] [DecidableEq K] {H : Nat}

structure Access (V : Laurent.Inputs I K H) where
  units : ∀ i, View K H 7800 (V.units i).val
  c : View K H 7800 V.c
  r : View K H 7800 V.r

variable [Fintype I] [DecidableEq I]

def ofStage {room : Room K H} {p : Path.Stage K H} {a : I → Path.Node K}
    (v : Branch room p a) (d : Curve.Data I K) (sign : I → Bool)
    (ha : Path.Independent a) (sym : ∀ i j, d.cp i j=d.cp j i)
    (rank : I → Nat) (inj : Function.Injective rank) :
    Access (Laurent.inputs p (p.args a d.X sign)
      ((p.alignment a d sign ha sym).matrix Path.inv Path.inv_eq rank)) where
  units i := by
    rcases i with (_|_) | i | ⟨i,j⟩
    · simp only [Laurent.inputs,p.unit_nome.unit_spec]
      exact v.access d sign ha sym rank inj .unitNome
    · change View K H 7800 (-1)
      exact View.one.neg.up (by decide)
    · exact v.access d sign ha sym rank inj (.argument i)
    exact v.access d sign ha sym rank inj (.matrix i j)
  c := v.access d sign ha sym rank inj .c
  r := v.access d sign ha sym rank inj .r

def keys (u : Enumeration I) : Enumeration (Laurent.Key I) :=
  let p : Fin (Fintype.card I*Fintype.card I) ≃ (I×I) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr u u)
  let v := finSumFinEquiv.symm.trans (Equiv.sumCongr u p)
  (finCongr (Laurent.key_card I)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finTwoEquiv v))

def rows (a : Laurent.Gates) : Enumeration (Laurent.Row a) :=
  finCongr (Fintype.card_fin _)

def choices (a : Laurent.Gates) : Enumeration (Laurent.Choice a) :=
  (finCongr (Laurent.choices a)).trans finFunctionFinEquiv.symm

theorem choice_digit (a : Laurent.Gates) (j : Fin (Fintype.card (Laurent.Choice a)))
    (i : Laurent.Row a) : (choices a j i).val=j.val/4^i.val%4 := rfl

namespace Access
variable {V : Laurent.Inputs I K H} (v : Access V) (room : Room K H) (s : K)

def pos (i : Laurent.Key I) : Scalar K 7803 ((V.pos i).eval s) :=
  (v.units i).value room s

def neg (i : Laurent.Key I) : Scalar K 7818 ((V.neg i).eval s) :=
  ((v.units i).inverse room (V.units i).mul_inv).value room s

def cAt : Scalar K 7803 ((Jet.rep V.c).eval s) := v.c.value room s

def rAt : Scalar K 7803 ((Jet.rep V.r).eval s) := v.r.value room s

end Access
end
end ECDLP.Tate.Schedule.LaurentReader
