import Review.formal.TateLazyWire

/-!
# The field-label query with tree-free clearing
The signed numerator wire is used inside every branch, before restoring
its common denominator power. All other coefficient schedules agree
with the original transfer implementation.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open ECDLP.Tate.Lattice Clear Transfer LaurentReader
noncomputable section
variable {w : LaurentReader.Budget} {q H power : Nat} [Fact q.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {a : Clear.Chart I (ZMod q) H} (v : Inputs a) (enum : Enumeration I)
  (cap : Capacity I (ZMod q) H power) (pick : Picker I)
  (box : (I → Bool) → Nat → ZMod q)
  (hq : q≤w.scans) (hi : Fintype.card I≤4*w.dim)

def sample (s : I → Bool) (u : ZMod q) : Word (ZMod q) 7807 (Fraction.depth I) :=
  let weights := Word.prod enum cap.axes (v.w cap s u)
  let clear := (product (v.x cap s u) enum pick hq hi cap).pow cap.power
  let t := ((weights.up (Nat.le_succ _) le_rfl).mul clear).wide
  (t.mul ((Inputs.b cap box s u).up (by decide) le_rfl)).wide

theorem sample_eq (s : I → Bool) (u : ZMod q) :
    (sample v enum cap pick box hq hi s u).run =
      (v.sample enum cap pick box s u).run := by
  simp only [sample,Inputs.sample,Inputs.clear,Word.run_wide,Word.run_mul,
    Word.run_up,Word.run_pow,product_eq,Fraction.run_eq,Stream.run_eq]

def recover (s : I → Bool) (j : Nat) : Word (ZMod q) 7811 (Fraction.depth I) :=
  Word.extract j (sample v enum cap pick box hq hi s)

theorem recover_eq (s : I → Bool) (j : Nat) :
    (recover v enum cap pick box hq hi s j).run =
    (v.recover enum cap pick box s j).run := by
  simp only [recover,Inputs.recover,Word.run_extract,sample_eq]

def finish : Word (ZMod q) 7813 (Fraction.depth I) :=
  Word.loop false cap.inner fun j =>
    Word.sum (Enumeration.signs enum) cap.signs fun s =>
      recover v enum cap pick box hq hi s j

theorem finish_eq : (finish v enum cap pick box hq hi).run =
    (v.finish enum cap pick box).run := by
  let e := Enumeration.signs enum
  change (∑ j : Fin (H+1), (Word.sum e cap.signs (fun s =>
    recover v enum cap pick box hq hi s j)).run)=
    ∑ j : Fin (H+1), (Word.sum e cap.signs (fun s => v.recover enum cap pick box s j)).run
  simp only [Word.run_sum,recover_eq]

end
end ECDLP.Tate.Schedule.Lazy
