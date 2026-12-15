import Review.formal.TateEngineBranch

/-!
# Computing the quadratic scale
A triangular factor matrix fixes the singleton and pair normalization
of the net. Each factor can be streamed independently from at most
two starting points and three input weights.
-/
namespace ECDLP.Tate.Schedule.Branch
set_option autoImplicit false
noncomputable section
variable {I K : Type} [Field K] [Fintype K] [DecidableEq K] {H : Nat}
    {room : Room K H} {p : Path.Stage K H} {a : I → Path.Node K}
    [Fintype I] [DecidableEq I] (b : Branch room p a) (d : Curve.Data I K) (sign : I → Bool)
    (ha : Path.Independent a) (sym : ∀ i j, d.cp i j=d.cp j i)

def single (i : I) : (base room).C 151
    (((p.alignment a d sign ha sym).singleFactor Path.inv Path.inv_eq i : (Jet K H)ˣ) : Jet K H) :=
  let e := base room
  let h := p.alignment a d sign ha sym
  let z := b.source.up (m:=138) (by decide)
  let v := e.mul b.reciprocal (z.E2 (b.argument d sign i))
  e.mul (weightPath room (d.c i)) (e.inverse v (Path.inv_eq _ (h.r_unit.mul (h.one i))))

def pair (i j : I) (ne : i≠j) : (base room).C 152
    (((p.alignment a d sign ha sym).pairFactor Path.inv Path.inv_eq i j : (Jet K H)ˣ) :
      Jet K H) := by
  rw [Curve.Alignment.pairFactor,dite_eq_left ne]
  let e := base room
  let h := p.alignment a d sign ha sym
  let z := b.source.up (m:=139) (by decide)
  let v := e.mul b.reciprocal (z.E2 (e.times (b.argument d sign i) (b.argument d sign j)))
  exact e.mul (weightPath room (d.cp i j))
    (e.inverse v (Path.inv_eq _ (h.r_unit.mul (h.two _ _ ne))))

def matrix (rank : I → Nat) (i j : I) :
    (base room).C 154 ((p.alignment a d sign ha sym).matrix Path.inv Path.inv_eq rank i j 1) := by
  let e := base room
  rw [Curve.Alignment.matrix,Lattice.factors]
  split
  · rw [Char.powers_one]
    exact e.up (b.single d sign ha sym i) (by decide)
  · rename_i ne
    split
    · rw [Char.powers_one,div_eq_mul_inv,Units.val_mul]
      let u := (p.alignment a d sign ha sym).singleFactor Path.inv Path.inv_eq
      let v : (base room).C 152 ((↑(u i*u j)):Jet K H) :=
        e.mul (b.single d sign ha sym i) (b.single d sign ha sym j)
      let r := e.inverse v (Units.mul_inv (u i*u j))
      exact e.mul (b.pair d sign ha sym i j ne) r
    exact e.up e.one (by decide)

end
end ECDLP.Tate.Schedule.Branch
