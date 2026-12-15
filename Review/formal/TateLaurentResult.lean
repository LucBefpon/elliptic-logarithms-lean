import Review.formal.TateLaurentScalar

/-!
# Linking every charged histogram to the unscaled coefficient
Only the requested coefficient is returned. One residue is retained as
the accumulator across distinct choices and distinct marker monomials.
-/
namespace ECDLP.Tate.Schedule.LaurentReader.Batch
set_option autoImplicit false
open Laurent FourierBox
noncomputable section
variable {w : Budget} {I : Type} [Fintype I] {q H n D : Nat} [Fact q.Prime]
  {g : TableOracle} {u : Job I w.dim} {V : Inputs I (ZMod q) H}
  (c : Batch w g V u n D) (j : Nat)

def one (a : Gates) (ha : a ∈ Marker.code u.tree) (b : Choice a) :
    Schedule.Word (ZMod q) 7826 0 :=
  Schedule.Word.extract j fun s =>
    c.v.atPoint c.fit c.enum s a b (c.count.rows a ha) (fun t => (c.scalar t a ha b).val)

theorem one_eq (a : Gates) (ha : a ∈ Marker.code u.tree) (b : Choice a) :
    (c.one j a ha b).run=u.one (asOracle g) V a b j := by
  simp only [one,Schedule.Word.run_extract,Access.atPoint_eq,Run.ok]
  rfl

def mono (a : Gates) (ha : a ∈ Marker.code u.tree) : Schedule.Word (ZMod q) 7827 0 :=
  Schedule.Word.sum (choices a) (by rw [ZMod.card]; exact c.count.choices a ha)
    (c.one j a ha)

theorem mono_eq (a : Gates) (ha : a ∈ Marker.code u.tree) :
    (c.mono j a ha).run=u.monomial (asOracle g) V a j := by
  simp only [mono,Schedule.Word.run_sum,one_eq,Job.monomial]

def outer : Schedule.Word (ZMod q) 7828 0 :=
  let l := Marker.code u.tree
  Schedule.Word.loop false (l:=l.length) (by rw [ZMod.card]; exact c.count.terms)
    fun i => c.mono j (l.get i) (l.get_mem i)

theorem outer_eq : (c.outer j).run=u.output (asOracle g) V j := by
  let l := Marker.code u.tree
  change (∑ i : Fin l.length, (c.mono j (l.get i) (l.get_mem i)).run)=_
  simp only [mono_eq]
  let f := fun a => u.monomial (asOracle g) V a j
  have e := List.map_ofFn (f:=l.get) (g:=f)
  rw [List.ofFn_get] at e
  change (∑ i : Fin l.length, f (l.get i))=(l.map f).sum
  rw [e,List.sum_ofFn]
  rfl

def result : Run w 15675 (62778+w.reserve) (u.output (asOracle g) V j) := by
  let y := c.outer j
  let x : Scalar (ZMod q) 7828 (u.output (asOracle g) V j) :=
    ⟨y.code,c.outer_eq j,by simpa using y.time,y.space⟩
  exact (Run.scalar w 7847 (31465+w.reserve) x c.lim).up le_rfl (by omega)

end
end ECDLP.Tate.Schedule.LaurentReader.Batch
