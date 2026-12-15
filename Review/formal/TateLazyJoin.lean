import Review.formal.TateLazyMicro
import Review.formal.TateLazyPadding

/-!
# Seven-child arithmetic on the four stored residues
The local instruction trees have constant size. Every input is one of
the child residues, including at zeros of the determinants.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open ECDLP.Tate.Lattice Clear
variable {K I : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq I]

def point (u : Four K) : (Fraction.budget K 0).Pair 0 (⟨0,0⟩:Coordinate PUnit) :=
  ⟨(Diff.read u.1.1,Diff.read u.1.2),(Diff.read u.2.1,Diff.read u.2.2)⟩

theorem point_eq (u : Four K) : (Fraction.interp K 0).point (point u)=toPair u := by
  simp only [Clear.Budget.Hom.point,point,toPair,Fraction.interp,Diff.run_read]

def flip (x : (Fraction.budget K 0).C 2 0) : (Fraction.budget K 0).C 4 0 :=
  (x.2.up (by decide),x.1.up (by decide))

theorem flip_eq (x : (Fraction.budget K 0).C 2 0) :
    (Fraction.interp K 0).map (flip x) = ((Fraction.interp K 0).map x).swap := rfl

def swapInput (x : (Fraction.budget K 0).C 0 0) : (Fraction.budget K 0).C 0 0 := x.swap

theorem swap_eq (x : (Fraction.budget K 0).C 0 0) :
    (Fraction.interp K 0).map (swapInput x) = ((Fraction.interp K 0).map x).swap := rfl

def joinCode (x y z u v w t : Four K) : Micro K 25 :=
  let p := point x
  let q := point y
  let l := point z
  let m := point t
  output (p.join (x:=0) (y:=0) (z:=0) q l (point u) (point v) (point w)
    (flip (p.det m)) (flip (p.det l)) (swapInput q.e))

theorem join_eq (x y z u v w t : Four K) :
    value (joinCode x y z u v w t)=combine x y z u v w t := by
  rw [joinCode,output_eq]
  erw [Clear.Budget.Hom.join]
  simp only [flip_eq,swap_eq,Clear.Budget.Hom.det,Clear.Budget.Hom.map_e,point_eq]
  rfl

theorem unpad (E : Key I → K) {v : I → Int} {k l : Nat} (r : Ready v k) (h : k≤l) :
    value (terminalCode E r)=leaf E (pad r h) :=
  (terminal_eq E r).trans (actual_eq E r.val r.property (r.property.trans h))

end ECDLP.Tate.Schedule.Lazy
