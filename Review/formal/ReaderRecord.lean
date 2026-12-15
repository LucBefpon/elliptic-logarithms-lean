import Review.formal.ReaderBlock

/-!
# Independent prefix check for the complete elliptic query

Use the public types of fields, curves and points. This also compares
records of different characteristics and different extension degrees.
Validity proofs need no bits on the tape.
-/
namespace EllipticLogarithm.Reader
set_option autoImplicit false
open _root_.EllipticLogarithm.Reader.Tree
open Polynomial WeierstrassCurve

variable {p : ℕ} {f : (ZMod p)[X]} {W : Affine (AdjoinRoot f)}

noncomputable def equation (h : f.Monic) (C : Affine (AdjoinRoot f)) : Tree :=
  let v := elem h
  join (v C.a₁) (join (v C.a₂) (join (v C.a₃) (join (v C.a₄) (v C.a₆))))

noncomputable def location (h : f.Monic) : W.Point → Tree
  | .zero => join (atom 0) (join (elem h 0) (elem h 0))
  | .some x y _ => join (atom 1) (join (elem h x) (elem h y))

theorem wire_location (h : f.Monic) (P : W.Point) :
    wire (location h P) = point h P := by
  cases P <;> simp only [wire,location,point,wire_elem]

theorem equation_injective [NeZero p] (h : f.Monic) (ne : f ≠ 1) :
    Function.Injective (equation h) := by
  intro A B e
  simp only [equation,join.injEq] at e
  obtain ⟨e₁,e₂,e₃,e₄,e₆⟩ := e
  have v := elem_injective h ne
  exact WeierstrassCurve.ext (v e₁) (v e₂) (v e₃) (v e₄) (v e₆)

theorem location_injective [NeZero p] (h : f.Monic) (ne : f ≠ 1) :
    Function.Injective (location h (W:=W)) := by
  intro P Q e
  cases P <;> cases Q <;> simp only [location,join.injEq,atom.injEq] at e
  · rfl
  · exact (Nat.zero_ne_one e.1).elim
  · exact (Nat.one_ne_zero e.1).elim
  · obtain rfl := elem_injective h ne e.2.1
    obtain rfl := elem_injective h ne e.2.2
    rfl

structure Request where
  p : ℕ
  prime : p.Prime
  f : (ZMod p)[X]
  monic : f.Monic
  irreducible : Irreducible f
  W : Affine (AdjoinRoot f)
  smooth : W.IsElliptic
  P : W.Point
  Q : W.Point

noncomputable def syntaxTree (i : Request) : Tree :=
  join (join (atom i.p) (modulus i.f))
    (join (equation i.monic i.W) (join (location i.monic i.P) (location i.monic i.Q)))

theorem grammar (i : Request) :
    wire (syntaxTree i) = input i.monic i.W i.P i.Q := by
  simp only [syntaxTree,wire,modulus,wire_vector,equation,wire_elem,wire_location,input]

theorem tree_injective : Function.Injective syntaxTree := by
  rintro ⟨p,hp,f,hf,ir,W,hw,P,Q⟩ ⟨p',hp',g,hg,ir',V,hv,P',Q'⟩ e
  simp only [syntaxTree,join.injEq,atom.injEq] at e
  obtain ⟨⟨rfl,m⟩,w,a,b⟩ := e
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain rfl := modulus_eq hf hg m
  obtain rfl := equation_injective hf ir.ne_one w
  obtain rfl := location_injective hf ir.ne_one a
  obtain rfl := location_injective hf ir.ne_one b
  rfl

/-- The field presentation, equation, both points and any suffix are uniquely determined. -/
theorem input_prefix {i j : Request} {s t : List Bool}
    (h : input i.monic i.W i.P i.Q ++ s = input j.monic j.W j.P j.Q ++ t) :
    i = j ∧ s = t := by
  rw [←grammar,←grammar] at h
  obtain ⟨q,r⟩ := wire_cut h
  exact ⟨tree_injective q,r⟩

theorem input_injective :
    Function.Injective (fun i : Request => input i.monic i.W i.P i.Q) := by
  intro i j h
  exact (input_prefix (i:=i) (j:=j) (s:=[]) (t:=[]) (congrArg (· ++ []) h)).1

#print axioms input_prefix
#print axioms input_injective
end EllipticLogarithm.Reader
