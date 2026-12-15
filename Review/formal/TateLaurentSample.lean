import Review.formal.TateLaurentAccess

/-!
# External factors and restoration in one field sample
The remaining read is the histogram at the current label. A separate
integer schedule will construct it from signed Fourier numerators.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Transfer
noncomputable section
variable {K I : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype I] {H : Nat}

structure Fit (I K : Type) [Fintype I] [Fintype K] (H : Nat) : Prop where
  room : Room K H
  keys : Fintype.card (Laurent.Key I)≤Fintype.card K
  cap : Laurent.cap H≤Fintype.card K

omit [Field K] [DecidableEq K] in
theorem Fit.make (room : Room K H) (h : 0<H)
    (r : Laurent.allowance (Fintype.card I) H<Fintype.card K-1) : Fit I K H := by
  unfold Laurent.allowance at r
  have c : 0<Laurent.cap H := Nat.succ_pos _
  have d := Nat.le_mul_of_pos_right (Laurent.keys (Fintype.card I)) (Nat.mul_pos c h)
  refine ⟨room,?_,by omega⟩
  rw [Laurent.key_card]
  change Laurent.keys _≤_
  omega

namespace Access
variable {V : Laurent.Inputs I K H} (v : Access V) (fit : Fit I K H)
    (enum : Enumeration I) (s : K)

def scale : Scalar K 7805 ((Jet.rep V.r).eval s^2 * (Jet.rep V.c).eval s^4) :=
  let u := fit.room.loops
  ((v.rAt fit.room s).pow (by omega)).mul ((v.cAt fit.room s).pow (by omega))

def scalar (z : Marker.Gate) (k : Fin 4) :
    Scalar K 7806 (Laurent.scalar ((Jet.rep V.c).eval s) ((Jet.rep V.r).eval s) z k) := by
  cases z <;> simp only [Laurent.scalar] <;> split
  · exact (v.cAt fit.room s).neg.up (by decide)
  · exact (v.cAt fit.room s).up (by decide)
  · exact (v.scale fit s).up (by decide)
  · exact (Scalar.read 0).up (by decide)
  · exact (v.scale fit s).up (by decide)
  · exact (Scalar.read 0).up (by decide)
  · exact (v.scale fit s).neg
  exact (Scalar.read 0).up (by decide)

def restore : Word K 7820 0 :=
  Word.prod (keys enum) fit.keys fun i => Word.scalar ((v.neg fit.room s i).pow fit.cap)

theorem restore_eq :
    (v.restore fit enum s).run=∏ i, ((V.neg i).eval s)^(Laurent.cap H) := by
  simp only [restore,Word.run_prod,Word.run_scalar]

variable (a : Laurent.Gates) (b : Laurent.Choice a) (len : a.length≤H)

def factor : Word K 7807 0 :=
  Word.prod (rows a) (by rw [Fintype.card_fin]; have := fit.room.loops; omega)
    fun i => Word.scalar (v.scalar fit s (a.get i) (b i))

theorem factor_eq : (v.factor fit s a b len).run=
    Laurent.factor ((Jet.rep V.c).eval s) ((Jet.rep V.r).eval s) a b := by
  simp only [factor,Word.run_prod,Word.run_scalar,Laurent.factor]

def atPoint (read : K → K) : Word K 7822 0 :=
  let g := (v.restore fit enum s).mul (Word.read (read s))
  let c := (v.factor fit s a b len).up (m:=7821) (by decide) le_rfl
  (c.mul g.wide).wide

theorem atPoint_eq (read : K → K) : (v.atPoint fit enum s a b len read).run=
    Laurent.factor ((Jet.rep V.c).eval s) ((Jet.rep V.r).eval s) a b *
      ((∏ i, ((V.neg i).eval s)^(Laurent.cap H)) * read s) := by
  simp only [atPoint,Word.run_wide,Word.run_mul,Word.run_up,Word.run_read,factor_eq,restore_eq]

end Access
end
end ECDLP.Tate.Schedule.LaurentReader
