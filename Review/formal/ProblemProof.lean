import Review.formal.ProblemEncoding

/-!
# Discharge the independent statement

The target proposition is defined in a separate module whose imports are
all public Mathlib modules. It contains no auxiliary algorithm, resource
predicate or cost model from the rest of the project.
-/
namespace EllipticLogarithm
set_option autoImplicit false
open Polynomial WeierstrassCurve Turing
open ECDLP ECDLP.RAM ECDLP.Parameters ECDLP.Verified ECDLP.GroupReduction
open ECDLP.Post.Ordinal

theorem tape_eq (m : ℕ) (s : List Bool) : tape m s = word m s := by
  unfold tape word
  congr 1
  apply List.map_congr_left
  intro a _
  cases a <;> rfl

theorem output_eq (a : Answer) :
    Conclusion.reply a = pair (nat a.order) (nat (optionNat a.log?)) := by
  rw [Conclusion.reply,answerData,joined,number,number]

theorem run_of_path {m n : ℕ} {M : TM0.Machine (Fin (m+4)) (Fin (n+1))}
    {x y : List Bool} {t S : ℕ}
    (d : Trajectory M (word m x) (word m y) t S) : run M x y t S := by
  obtain ⟨a,b,r,c,j,g,h,steps,inside,final⟩ := d
  simp only [word,List.length_cons,List.length_map] at a b
  unfold run
  rw [tape_eq,tape_eq]
  refine ⟨by omega,by omega,r,c,j,g,h,?_,inside,final⟩
  intro i lt
  obtain ⟨s,p⟩ := steps i lt
  refine ⟨s,p.trans ?_⟩
  rcases M (c i).q (c i).Tape.head with _ | ⟨q,a⟩
  · rfl
  cases a with
  | move d => cases d <;> rfl
  | write _ => rfl

theorem decoded {G : Type} [AddCommGroup G] [Finite G] {P Q : G} {a : Answer}
    (good : Presentation.Statement P Q a) : answer P Q a.order (optionNat a.log?) := by
  obtain ⟨u,no,yes,least⟩ := good
  have present (k : ℕ) : optionNat a.log? = k+1 ↔ a.log? = some k := by
    cases a.log? <;> simp [optionNat]
  have absent : optionNat a.log? = 0 ↔ a.log? = none := by
    cases a.log? <;> simp [optionNat]
  refine ⟨⟨u.symm ▸ addOrderOf_pos _,u.symm ▸ addOrderOf_nsmul_eq_zero P,?_⟩,
    absent.trans ⟨?_,?_⟩,fun k => (present k).trans (yes k),
    fun k eq => least k ((present k).mp eq)⟩
  · intro v pos zero
    rw [u]
    exact Nat.le_of_dvd pos ((addOrderOf_dvd_iff_nsmul_eq_zero).mpr zero)
  · intro miss j val
    exact no.mp miss (AddSubgroup.mem_zmultiples_iff.mpr
      ⟨(j:ℤ),(natCast_zsmul P j).trans val⟩)
  · intro none
    cases e : a.log? with
    | none => rfl
    | some k => exact (none k ((yes k).mp e).2).elim

private theorem points_finite {K : Type} [Field K] [Finite K] (W : Affine K) : Finite W.Point := by
  let coords : W.Point → Option (K × K)
    | .zero => none
    | .some x y _ => some (x,y)
  apply Finite.of_injective coords
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨z,w,g⟩) e
  · rfl
  · simp [coords] at e
  · simp [coords] at e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (x,y) = (z,w) from Option.some.inj e)
    rfl

/-- A single ordinary Turing machine for the Mathlib-only problem. -/
theorem solution : statement := by
  obtain ⟨m,n,A,C,D,ok⟩ := Fixed.ecdlp_fixed
  refine ⟨m,n,machine A,4*C,D,?_⟩
  intro p hp f h hf W hW P Q
  let i := Presentation.instanceOf (F:=model h) (coord h) P Q
  let _ : Finite (AdjoinRoot f) := Finite.of_equiv (model h).K (coord h).symm.toEquiv
  let _ : Finite W.Point := points_finite W
  obtain ⟨lo,hi,a,t,S,g,tw,sp,_,ls,lr,path,_⟩ := ok i
  have answer_ok := decoded ((Presentation.iff_solved (F:=model h) (coord h) P Q a).mp g)
  have card : i.F.q=p^f.natDegree := Extension.fromMonic_card f h hf.out
  have inp : Conclusion.query Fixed.input i = input h W P Q := input_eq h P Q
  have two : 2 ≤ i.F.q := i.F.prime.two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have br := clock_real (two_le_bits two) tw
  rw [inp,output_eq] at path
  rw [inp,card] at lo hi
  rw [inp] at lr ls
  rw [card] at br sp
  refine ⟨lo,hi,a.order,optionNat a.log?,t,S,answer_ok,run_of_path path,?_,sp,?_,ls⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact br
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact lr

#print axioms solution

end EllipticLogarithm
