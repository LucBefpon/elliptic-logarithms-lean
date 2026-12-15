import Review.formal.TateLaurentSample

/-!
# The field-valued outer schedule for one Laurent coefficient
One streamed histogram per interpolation label remains as a read. The
following program also charges all sheet choices and marker products.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Transfer
noncomputable section
variable {I : Type} [Fintype I] {H d q : Nat} [Fact q.Prime]

structure Counts (u : Laurent.Job I d) (H q : Nat) : Prop where
  rows : ∀ a ∈ Marker.code u.tree, a.length≤H
  choices : ∀ a ∈ Marker.code u.tree, Fintype.card (Laurent.Choice a)≤q
  terms : (Marker.code u.tree).length≤q

namespace Counts
variable {u : Laurent.Job I d}
omit [Fintype I] [Fact q.Prime] in
theorem make {n D m : Nat} (h : u.Valid H n D) (dep : u.tree.depthOK m)
    (leaves : u.tree.leaves≤2*m) (room : 2^(6*m)≤q) : Counts u H q := by
  refine ⟨fun a ha => (h.small a ha).len,?_,?_⟩
  · intro a ha
    have := Marker.length_bound u.tree dep a ha
    rw [Laurent.choices,show (4:Nat)=2^2 from rfl,←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans room
  rw [(Marker.count u.tree).1]
  have : 6*m<2^(6*m) := Nat.lt_two_pow_self
  omega

end Counts
namespace Access
variable {V : Laurent.Inputs I (ZMod q) H} (v : Access V)
    (fit : Fit I (ZMod q) H) (enum : Enumeration I) (u : Laurent.Job I d)
    (h : Counts u H q) (o : FourierBox.Oracle) (j : Nat)

def one (a : Laurent.Gates) (ha : a ∈ Marker.code u.tree) (b : Laurent.Choice a) :
    Word (ZMod q) 7826 0 :=
  Word.extract j fun s => v.atPoint fit enum s a b (h.rows a ha)
    (V.read o (FourierBox.layout d a) (Laurent.lower H a b u.lo) (Laurent.length H a b u.B)
      (u.expr a b))

theorem one_eq (a : Laurent.Gates) (ha : a ∈ Marker.code u.tree) (b : Laurent.Choice a) :
    (v.one fit enum u h o j a ha b).run=u.one o V a b j := by
  simp only [one,Word.run_extract,atPoint_eq]
  rfl

def mono (a : Laurent.Gates) (ha : a ∈ Marker.code u.tree) : Word (ZMod q) 7827 0 :=
  Word.sum (choices a) (by rw [ZMod.card]; exact h.choices a ha)
    (v.one fit enum u h o j a ha)

theorem mono_eq (a : Laurent.Gates) (ha : a ∈ Marker.code u.tree) :
    (v.mono fit enum u h o j a ha).run=u.monomial o V a j := by
  simp only [mono,Word.run_sum,one_eq,Laurent.Job.monomial]

def output : Word (ZMod q) 7828 0 :=
  let c := Marker.code u.tree
  Word.loop false (l:=c.length) (by rw [ZMod.card]; exact h.terms)
    fun i => v.mono fit enum u h o j (c.get i) (c.get_mem i)

theorem output_eq : (v.output fit enum u h o j).run=u.output o V j := by
  let c := Marker.code u.tree
  change (∑ i : Fin c.length, (v.mono fit enum u h o j (c.get i) (c.get_mem i)).run)=_
  simp only [mono_eq]
  let f := fun a => u.monomial o V a j
  have e := List.map_ofFn (f:=c.get) (g:=f)
  rw [List.ofFn_get] at e
  change (∑ i : Fin c.length, f (c.get i))=(c.map f).sum
  rw [e,List.sum_ofFn]
  rfl

theorem output_budget (t s : Nat) (ht : 1≤t) :
    let a := (v.output fit enum u h o j).code
    a.elapsed t≤radix (ZMod q)^7828*t ∧ a.peak s≤31313+s := by
  let a := v.output fit enum u h o j
  have e := a.time
  rw [pow_zero,one_mul] at e
  exact ⟨(a.code.elapsed_le t ht).trans (Nat.mul_le_mul_right _ e),
    (a.code.peak_le s).trans (Nat.add_le_add_right a.space _)⟩

end Access
end
end ECDLP.Tate.Schedule.LaurentReader
