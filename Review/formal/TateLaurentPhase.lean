import Review.formal.TateLaurentEntry

/-!
# Constructing the signed frequency at each polarization point
The two logarithms use only auxiliary field scans. Each positive sample
is a charged read supplied by the field schedule in TateLaurentAccess.
-/
namespace ECDLP.Tate.Schedule.LaurentReader.Probe
set_option autoImplicit false
open Integer Laurent
noncomputable section
variable {I J : Type} [Fintype I] {H n D d q : Nat} [Fact q.Prime]
    (V : Inputs I (ZMod q) H) (fit : Fit I (ZMod q) H) (enum : Transfer.Enumeration I)
    (s : ZMod q)

def frequency {e : Vec J → Laurent.Word I} {y : Vec J}
    (r : Vector (work q) 11 567 (e y)) :
    Cost (work q) 15 1186 (V.freq e s y) := by
  have k := fit.keys
  have m := fit.cap
  rw [ZMod.card] at k m
  let a := Aux.base q
  let c := Register.nat (p:=0) (cap H) (m.trans small)
  let u := ((log (P:=0) small a s).mul (r (.inl false)))
  let z := fun i => (V.pos i).eval s
  exact u.add (Register.table (keys enum) (k.trans small)
    (f:=fun i => (Aux.log a (z i):Int)*((cap H:Int)+e y i))
    (fun i => (log small a (z i)).mul (c.add (r i))))

variable (u : Job I d) (h : u.Valid H n D) (dim : d≤q)
    (narrow : ∀ j i, (u.x j i).Bounded (D+3))
    (a : Gates) (ha : a ∈ Marker.code u.tree) (b : Choice a)

def form := V.freq (u.expr a b) s ∘ FourierBox.pull (FourierBox.layout d a)

def probe (y : Vec (Fin (d+a.length*4))) (hy : ∀ i, (y i).natAbs ≤ 2) :
    Cost (work q) 15 1186 (form V s u a b y) := by
  have hl := fit.room.loops
  rw [ZMod.card] at hl
  have l : H≤work q := (show H≤q by omega).trans small
  exact frequency V fit enum s (e:=u.expr a b)
    (y:=FourierBox.pull (FourierBox.layout d a) y)
    (expr u h l (dim.trans small) narrow ha b _ (fun _ => hy _))

end
end ECDLP.Tate.Schedule.LaurentReader.Probe
