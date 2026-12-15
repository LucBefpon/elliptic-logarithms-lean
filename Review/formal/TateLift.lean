import Review.formal.TateNodes
import Review.formal.TateAlignment

/-!
# A simultaneous lift of arbitrary univariate data
Only pair symmetry is needed at the endpoint. The endpoint ordinates
enter when selecting the value after summing over all branches.
-/
namespace ECDLP.Tate.Path
set_option autoImplicit false
noncomputable section
variable {K I : Type} [Field K] {H : Nat}

def weight (H : Nat) (v : K) : Jet K H := 1+Jet.X*(Jet.C v-1)

theorem weight_unit (v : K) : IsUnit (weight H v) := by
  apply Jet.unit
  simp [weight]

namespace Stage
variable (p : Stage K H) (a : I → Node K) (d : Curve.Data I K) (sign : I → Bool)

def data : Curve.Data I (Jet K H) where
  X i := (a i).abscissa H p.i (d.X i)
  Y i := p.Y (a i) (d.X i) (sign i)
  c i := weight H (d.c i)
  cp i j := weight H (d.cp i j)

theorem ordinate (i : I) :
    (2*(p.data a d sign).Y i+p.target.a₁*(p.data a d sign).X i+p.target.a₃)=
    (if sign i then p.T (a i) (d.X i) true else -p.T (a i) (d.X i) true) := by
  simp only [data,p.Y_value]
  cases sign i
  · exact p.T_neg _ _
  · rfl

theorem on : (p.data a d sign).On p.target :=
  fun i => p.equation_on (a i) (d.X i) (sign i)

variable [Fintype I] [DecidableEq I]

theorem safe (ha : Independent a) : (p.data a d sign).Safe := by
  refine ⟨fun _ => weight_unit _,fun _ _ _ => weight_unit _,?_⟩
  intro i j ne
  apply Jet.unit
  simp only [data,map_sub,Node.x_const]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ha.starts p.i i j ne))

theorem alignment (ha : Independent a) (sym : ∀ i j, d.cp i j=d.cp j i) :
    Curve.Alignment p.a p.target (p.data a d sign) (p.args a d.X sign) p.s p.r p.z p.k := by
  refine ⟨p.sr,p.k_square,Cubic.four_unit (twelve_map p.u Jet.C),p.matched,
    p.safe a d sign ha,?_,p.signed_unit a d.X sign ha,?_,?_⟩
  · exact fun i j => congrArg (weight H) (sym i j)
  · exact fun i => p.arg_x (a i) (d.X i) (sign i)
  · exact fun i => p.arg_y (a i) (d.X i) (sign i)

end Stage
end
end ECDLP.Tate.Path
