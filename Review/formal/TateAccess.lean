import Review.formal.TateEngineMatrix

/-!
# Uniform access to all auxiliary inputs
At most 7800 scalar ranks suffice for every coefficient. This deliberately
loose constant follows by using the same 50-rank allowance for simple ring
operations, product interpolation, and complete implicit inversions.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open ECDLP.Clear
noncomputable section

inductive Output (I : Type) where
  | env (k : Key I)
  | weight (i : I)
  | argument (i : I)
  | matrix (i j : I)
  | unitNome
  | c
  | r

variable {K I : Type} [Field K] [Fintype K] [DecidableEq K] {H : Nat}

omit [Field K] [DecidableEq K] in
theorem Room.of_bound (h : 8*(H+4)^4<Fintype.card K-1) : Room K H := by
  have t : 0≤H^2 := Nat.zero_le _
  have u : 0≤H^3 := Nat.zero_le _
  have v : 0≤H^4 := Nat.zero_le _
  refine ⟨?_,?_,?_,?_⟩
  · have : H+4≤8*(H+4)^4 := by linarith
    omega
  · apply lt_of_le_of_lt _ h; linarith
  · apply lt_of_le_of_lt _ h; linarith
  · apply lt_of_le_of_lt _ h
    unfold Inversion.outerBound Inversion.innerBound
    linarith

variable [Fintype I] [DecidableEq I]

def value (p : Path.Stage K H) (a : I → Path.Node K) (d : Curve.Data I K)
    (sign : I → Bool) (ha : Path.Independent a) (sym : ∀ i j, d.cp i j=d.cp j i)
    (rank : I → Nat) (inj : Function.Injective rank) : Output I → Jet K H
  | .env k => (p.model a d sign ha sym rank inj).env k
  | .weight i => (p.signs a d i).w (sign i)
  | .argument i => p.args a d.X sign i 1
  | .matrix i j => (p.alignment a d sign ha sym).matrix Path.inv Path.inv_eq rank i j 1
  | .unitNome => Path.tail p.t.q
  | .c => p.t.c
  | .r => p.r

namespace Branch
variable {room : Room K H} {p : Path.Stage K H} {a : I → Path.Node K}
    (b : Branch room p a) (d : Curve.Data I K) (sign : I → Bool)
    (ha : Path.Independent a) (sym : ∀ i j, d.cp i j=d.cp j i)
    (rank : I → Nat) (inj : Function.Injective rank)

def access (k : Output I) :
    View K H 7800 (value p a d sign ha sym rank inj k) := by
  change (base room).C 156 _
  let e := base room
  cases k with
  | env k => exact e.up (b.env d sign ha sym rank inj k) (by decide)
  | weight i => exact b.weight d sign i
  | argument i => exact e.up (b.argument d sign i) (by decide)
  | matrix i j => exact e.up (b.matrix d sign ha sym rank i j) (by decide)
  | unitNome => exact e.up b.unitNome (by decide)
  | c => exact e.up b.source.c (by decide)
  | r => exact e.up b.reciprocal (by decide)

def program (k : Output I) (j : Nat) : Code K :=
  (b.access d sign ha sym rank inj k j).code

theorem bounds (k : Output I) (j : Nat) :
    let v := b.program d sign ha sym rank inj k j
    v.run=Jet.coeff (value p a d sign ha sym rank inj k) j ∧
    v.time≤radix K^7800 ∧ v.maxSpace≤31201 :=
  let a := b.access d sign ha sym rank inj k j
  ⟨a.correct,a.time,a.space⟩

def sample (k : Output I) (u : K) :
    Scalar K 7803 ((Jet.rep (value p a d sign ha sym rank inj k)).eval u) :=
  (b.access d sign ha sym rank inj k).value room u

end Branch
end
end ECDLP.Tate.Schedule
