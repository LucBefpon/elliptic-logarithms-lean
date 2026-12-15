import Review.formal.TateExecMatrix
import Review.formal.TateLaurentAccess

/-!
# Finite coefficient generation from field data

The generator `sheet` and the dispatcher `access` have no `Fintype`,
`Jet`, order witness, or quotient-representative input. Their correctness
proofs use the ranked, semantically indexed schedules. Exact instruction
equality implies simultaneous transfer of result, time, and stack bounds.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open LaurentReader
variable {I K : Type} [Field K] [DecidableEq I] {H m q : ℕ}

namespace Sheet
variable (v : Sheet I K) (rank : I → ℕ)

def unit : Laurent.Key I → Stream K
  | .inl false => v.access rank .unitNome
  | .inl true => Stream.neg v.H (Stream.lit v.H 1)
  | .inr (.inl i) => v.argument i
  | .inr (.inr (i,j)) => v.matrix rank i j

def pos (s : K) (i : Laurent.Key I) := Stream.value v.H (v.unit rank i) s

def neg (s : K) (i : Laurent.Key I) :=
  Stream.value v.H (Stream.inv v.q v.H (v.unit rank i)) s

def cAt (s : K) := Stream.value v.H (v.u.c v.H v.nome) s
def rAt (s : K) := Stream.value v.H v.reciprocal s
def env (s : K) (k : Clear.Key I) := Stream.value v.H (v.input k) s
def w (s : K) (i : I) := Stream.value v.H (v.weight i) s

end Sheet

section
variable [Fintype I] [Fintype K] [DecidableEq K] {room : Room K H}
    {p : Path.Stage K H} {a : I → Path.Node K} (b : Branch room p a)
    (d : Curve.Data I K) (sign : I → Bool) (ha : Path.Independent a)
    (sym : ∀ i j, d.cp i j=d.cp j i) (rank : I → ℕ) (inj : Function.Injective rank)

theorem raw_unitAt (k : Laurent.Key I) :
    get ((ofStage b d sign ha sym rank inj).units k) = (page b d sign).unit rank k := by
  rcases k with (_|_)|i|⟨i,j⟩
  · exact raw_access b d sign ha sym rank inj .unitNome
  · exact (get_neg View.one).trans (congrArg (Stream.neg H) get_one)
  · exact raw_argument b d sign i
  exact raw_matrix b d sign ha sym rank i j

theorem raw_pos (s : K) (k : Laurent.Key I) :
    ((ofStage b d sign ha sym rank inj).pos room s k).code = (page b d sign).pos rank s k :=
  congrArg (fun x => Stream.value H x s) (raw_unitAt b d sign ha sym rank inj k)

theorem raw_neg (s : K) (k : Laurent.Key I) :
    ((ofStage b d sign ha sym rank inj).neg room s k).code = (page b d sign).neg rank s k := by
  unfold Access.neg Sheet.neg
  rw [get_value,get_inverse,raw_unitAt]
  rfl

theorem raw_cAt (s : K) :
    ((ofStage b d sign ha sym rank inj).cAt room s).code = (page b d sign).cAt s :=
  congrArg (fun x => Stream.value H x s) (raw_access b d sign ha sym rank inj .c)

theorem raw_rAt (s : K) :
    ((ofStage b d sign ha sym rank inj).rAt room s).code = (page b d sign).rAt s :=
  congrArg (fun x => Stream.value H x s) (raw_access b d sign ha sym rank inj .r)

theorem raw_env (s : K) (k : Clear.Key I) :
    (b.sample d sign ha sym rank inj (.env k) s).code = (page b d sign).env s k :=
  congrArg (fun x => Stream.value H x s) (raw_access b d sign ha sym rank inj (.env k))

theorem raw_w (s : K) (i : I) :
    (b.sample d sign ha sym rank inj (.weight i) s).code = (page b d sign).w s i :=
  congrArg (fun x => Stream.value H x s) (raw_access b d sign ha sym rank inj (.weight i))

end

variable [Fintype I] [Fact q.Prime]

theorem generated (room : Room (ZMod q) H) (g : (ZMod q)ˣ) (pos : 1≤H)
    (bound : 8*2^m<orderOf g) (rank : I → ℕ) (lt : ∀ i, rank i<m)
    (W : WeierstrassCurve.Affine (ZMod q)) (i : ZMod q) (u : 12*i=1)
    (d : Curve.Data I (ZMod q)) (sign : I → Bool)
    (ha : Path.Independent (Path.nodes g bound rank lt))
    (sym : ∀ i j, d.cp i j=d.cp j i) (inj : Function.Injective rank)
    (k : Output I) (j : ℕ) :
    let c := (sheet q H W g rank d sign).access rank k j
    let p := Path.make g H pos (Path.room6 g bound) W i u
    let a := Path.nodes g bound rank lt
    eval c = Jet.coeff (value p a d sign ha sym rank inj k) j ∧
      c.time ≤ (8*(q+2))^7800 ∧ c.maxSpace ≤ 31201 := by
  let b := branch room g pos bound rank lt W i u
  have e := raw_access b d sign ha sym rank inj k
  have m : page b d sign = sheet q H W g rank d sign :=
    (raw_sheet d sign room g pos bound rank lt W i u).trans (by rw [ZMod.card])
  rw [m] at e
  dsimp only
  rw [eval_eq,←e]
  have v := b.bounds d sign ha sym rank inj k j
  unfold radix at v
  rw [ZMod.card] at v
  exact v

end ECDLP.Tate.Schedule.Exec
