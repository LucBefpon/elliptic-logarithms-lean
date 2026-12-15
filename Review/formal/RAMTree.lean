import Review.formal.RAMChain

/-!
# Growing a right-associated addition tree one digit at a time
A leaf stores its weight and its chain of odd gates. A suffix stores
its order, leaf count, denominator gates and numerator rows.
-/
namespace ECDLP.RAM.MarkerProgram
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
open ECDLP.Tate.Uniform
open MathProofs.EllipticThreshold.ThetaMarker
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {r : β → Data} {l m : ι → List α}
variable {d n D j : ι → ℕ}

open ECDLP.Marker
variable {T : ι → Tree} {a : ι → List Factor}

def leaf (l : List Factor) := Data.pair (.n (weight l)) (enc gateData (digits l))

def treeData (t : Tree) :=
  Data.pair (.n t.order) (.pair (.n t.leaves)
    (.pair (enc gateData (off t)) (enc (enc gateData) (code t))))

abbrev LeafE (e : Env ι) (a : ι → List Factor) := Build e (fun i => leaf (a i))
abbrev TreeE (e : Env ι) (T : ι → Tree) := Build e (fun i => treeData (T i))

theorem LeafE.wt (h : LeafE e a) : NatE e (fun i => weight (a i)) := h.fst
theorem LeafE.gates (h : LeafE e a) : Chain e gateData (fun i => digits (a i)) := h.snd
theorem TreeE.wt (h : TreeE e T) : NatE e (fun i => (T i).order) := h.fst
theorem TreeE.len (h : TreeE e T) : NatE e (fun i => (T i).leaves) := h.snd.fst
theorem TreeE.den (h : TreeE e T) : Chain e gateData (fun i => off (T i)) := h.snd.snd.fst
theorem TreeE.rows (h : TreeE e T) : Chain e (enc gateData) (fun i => code (T i)) := h.snd.snd.snd
theorem TreeE.rowCount (h : TreeE e T) : NatE e (fun i => (code (T i)).length) :=
  h.len.congr fun i => (count (T i)).1.symm
theorem TreeE.denCount (h : TreeE e T) : NatE e (fun i => (off (T i)).length) :=
  (h.len.sub (NatE.lit _ 1)).congr fun i => by rw [←(count (T i)).2];omega

theorem LeafE.start (u : LeafE e a) : TreeE e (fun i => .leaf (a i)) :=
  u.wt.pair ((NatE.lit _ 1).pair ((NatE.lit _ 0).pair (u.gates.pair (NatE.lit _ 0))))

theorem TreeE.join (h : TreeE e T) (u : LeafE e a) :
    TreeE e (fun i => .join (.leaf (a i)) (T i)) := by
  have b := u.wt.pair h.wt
  have d := (NatE.lit _ 1).pair b
  have l := (NatE.lit _ 2).pair b
  have r := (NatE.lit _ 3).pair b
  have y := l.pair (h.den.append h.denCount u.gates)
  have z : Chain e (enc gateData) (fun i =>
      (code (T i)).map (fun w => Gate.right (weight (a i)) (T i).order :: w)) := by
    apply h.rows.map h.rowCount
    intro κ f ρ w x v
    exact (r.lift w).pair v
  have q := (u.wt.add h.wt).pair (((NatE.lit _ 1).add h.len).pair
    ((d.pair h.den).pair (y.pair z)))
  apply q.congr
  intro i
  simp only [treeData,Tree.order,Tree.leaves,off,Marker.code,List.nil_append,
    List.map_cons,List.map_nil,List.cons_append]
  rfl

end ECDLP.RAM.MarkerProgram

