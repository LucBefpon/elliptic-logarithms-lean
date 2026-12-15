import Review.formal.GroupWireQuery
import Review.formal.PostOrdinal

/-!
# A machine directly on ordinary lists of natural numbers

There are no field, group, isomorphism, basis-selector or solver
parameters in the input type. The field that interprets these lists is
the ordinary polynomial quotient. All constants and the entire table
are fixed before the record. No behavior is claimed on malformed words.
-/
namespace ECDLP.Conclusion
set_option autoImplicit false
open ECDLP.Parameters ECDLP.RAM ECDLP.Wire ECDLP.Post.Ordinal WeierstrassCurve Turing

private theorem finite_points {K : Type} [Field K] [Finite K] (W : Affine K) :
    Finite W.Point := by
  let coordinates : W.Point → Option (K × K)
    | .zero => none
    | .some x y _ => some (x,y)
  apply Finite.of_injective coordinates
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,a⟩) z
  · rfl
  · simp [coordinates] at z
  · simp [coordinates] at z
  · have w : (x,y)=(u,v) := Option.some.inj z
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
    rfl

theorem ecdlp_lists :
    ∃ (m n : ℕ) (A : Table m n) (C D : ℕ), ∀ (r : Record) (h : r.Valid),
      let _ : Fact r.p.Prime := ⟨h.prime⟩
      let _ : Fact (Irreducible r.modulus) := ⟨h.irreducible⟩
      let P := h.actual r.P h.base
      let Q := h.actual r.Q h.target
      let b := bits (r.p^r.degree)
      let x := word m (input r)
      ∃ (u : ℕ) (v : Option ℕ) (t S : ℕ),
        0 < u ∧ u = addOrderOf P ∧ (∀ j : ℕ, u ∣ j ↔ j • P = 0) ∧
        (v = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
        (∀ k, v = some k ↔ k < u ∧ k • P = Q) ∧
        (∀ k, v = some k → ∀ j : ℕ, j • P = Q → k ≤ j) ∧
        t ≤ 2^(C*width b) ∧
        (t:ℝ) ≤ (2:ℝ)^((4:ℝ)*C*Real.sqrt ((b:ℝ)*Real.log b)) ∧
        S+1 ≤ (b+1)^D ∧
        Trajectory (machine A) x (word m (output u v)) t S ∧
        (∀ i j, ListBlank.mk (word m (output i j)) ∈ TM0.eval (machine A) x ↔ i=u ∧ j=v) ∧
        ∃ c, simulate A x t S = some c ∧ c.head = 0 ∧
          c.tape = display S (word m (output u v)) ∧ read A c = none := by
  obtain ⟨m,n,A,C,D,all⟩ := ecdlp_table.{0}
  refine ⟨m,n,A,C,D,?_⟩
  intro r h
  let _ : Fact r.p.Prime := ⟨h.prime⟩
  let _ : Fact (Irreducible r.modulus) := ⟨h.irreducible⟩
  let _ : Finite r.K := h.finite
  let _ : r.curve.IsElliptic := h.nonsingular
  let _ : Finite r.curve.Point := finite_points r.curve
  obtain ⟨a,ord,absent,log,least,t,S,time,real,space,path,_,array⟩ :=
    (all r.K).2 h.field h.iso r.curve (h.actual r.P h.base) (h.actual r.Q h.target)
  rw [h.card] at time real space
  have y : reply a = output a.order a.log? := output_eq a
  have x : query Problem.input (Verified.Presentation.instanceOf (F:=h.field) h.iso
      (h.actual r.P h.base) (h.actual r.Q h.target)) = input r := by
    rw [h.presented]
    exact h.query
  rw [x,y] at path array
  refine ⟨a.order,a.log?,t,S,ord.symm ▸ addOrderOf_pos _,ord,?_,absent,log,least,
    time,real,space,path,?_,array⟩
  · intro j
    rw [ord,addOrderOf_dvd_iff_nsmul_eq_zero]
  · intro i j
    constructor
    · intro p
      exact unique_output.mp (word_injective m (Part.mem_unique p path.2.2.1))
    · rintro ⟨rfl,rfl⟩
      exact path.2.2.1

#print axioms ecdlp_lists
#print axioms Wire.coverage
#print axioms Wire.input_prefix
#print axioms Wire.output_prefix

end ECDLP.Conclusion
