import Review.formal.TateAnchors
import Review.formal.LiftOrdinate

/-!
# Low-degree input path for the integral lift
Endpoint values are arbitrary. The path ordinate before the split is
constant, and need not lie on the curve.
-/
namespace ECDLP.Tate.Path.Stage
set_option autoImplicit false
noncomputable section
open Polynomial ECDLP.Clear WeierstrassCurve
variable {I K : Type} [Field K] {H : Nat}
    (p : Stage K H) (a : I → Node K) (d : Curve.Data I K)

def path : Key I → K[X] :=
  input (tuple (p.W.map C) (C p.i) X)
    { X := fun i => C ((a i).start p.i)+X*(C (d.X i)-C ((a i).start p.i))
      Y := fun i => C (d.Y i)
      c := fun i => 1+X*(C (d.c i)-1)
      cp := fun i j => 1+X*(C (d.cp i j)-1) }

theorem low (k : Key I) : (p.path a d k).natDegree ≤ 2 := by
  cases k <;> simp only [path,input,tuple,quad,WeierstrassCurve.map] <;> compute_degree!

theorem endpoint (k : Key I) : (p.path a d k).eval 1=input p.W d k := by
  cases k <;> simp [path,input,tuple,quad,WeierstrassCurve.map] <;> ring

def base := (Jet.mk : K[X] →+* Jet K H) ∘ p.path a d

theorem base_eq : p.base a d =
    input p.target { X := fun i => (a i).abscissa H p.i (d.X i)
                     Y := fun i => Jet.C (d.Y i)
                     c := fun i => weight H (d.c i)
                     cp := fun i j => weight H (d.cp i j) } := by
  funext k
  cases k <;> simp [base,path,input,target,curve,tuple,quad,WeierstrassCurve.map,
    Node.abscissa,weight,map_ofNat]

theorem root (i : I) (s : Bool) :
    (p.Y (a i) (d.X i) s)^2 =
      Key.A (p.base a d) i * p.Y (a i) (d.X i) s + Key.B (p.base a d) i := by
  rw [p.base_eq]
  exact Key.on_curve (p.on a d (fun _ => s)) i

theorem separation (b : Node K) (x : K) : p.Y b x true-p.Y b x false=p.T b x true := by
  have e := p.Y_value b x true
  have f := p.Y_value b x false
  rw [p.T_neg] at f
  apply (Cubic.two_unit (twelve_map p.u Jet.C)).mul_left_cancel
  linear_combination e - f

def signs : Key.Signs (p.base a d) :=
  fun i => splitAt (p.root a d i true) (p.root a d i false)
    (u:=inv (p.T (a i) (d.X i) true)) (by rw [p.separation,inv_eq _ (p.T_unit _ _ _)])

theorem branch (s : I → Bool) :
    Key.branch (p.signs a d) s=input p.target (p.data a d s) := by
  funext k
  cases k with
  | Y i =>
    change (if s i then p.Y (a i) (d.X i) true else p.Y (a i) (d.X i) false)=
      p.Y (a i) (d.X i) (s i)
    cases s i <;> rfl
  | _ => simp only [Key.branch,Key.replace,p.base_eq,input,data]

end
end ECDLP.Tate.Path.Stage
