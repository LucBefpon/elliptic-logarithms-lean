import Review.formal.ClearMarker

/-!
# The same integral polynomial on every specialization

Use the full direct product of the input ring and all auxiliary
truncation rings. This proof is purely algebraic and never constructs
the product in the algorithm. In particular the existential formula
is independent of the auxiliary prime and the signs of the ordinates.
-/
namespace ECDLP.Clear.Model
set_option autoImplicit false
open ECDLP.Tate WeierstrassCurve
variable {I J : Type} [DecidableEq I] {R : J → Type} [∀ j, CommRing (R j)]
  (M : (j : J) → Model I (R j))

def curve : Affine ((j : J) → R j) :=
  ⟨fun j => (M j).W.a₁,fun j => (M j).W.a₂,fun j => (M j).W.a₃,
   fun j => (M j).W.a₄,fun j => (M j).W.a₆⟩

def points : Curve.Data I ((j : J) → R j) where
  X i j := (M j).data.X i
  Y i j := (M j).data.Y i
  c i j := (M j).data.c i
  cp i k j := (M j).data.cp i k

def coord (v : I → ℤ) : Coordinate ((j : J) → R j) :=
  ⟨fun j => ((M j).k v).e,fun j => ((M j).k v).h⟩

theorem family_pi : Family (Curve.cubic (curve M)) (coord M) where
  zero := by
    exact Coordinate.ext (funext fun j => congrArg Coordinate.e (M j).family.zero)
      (funext fun j => congrArg Coordinate.h (M j).family.zero)
  even v := Coordinate.ext (funext fun j => congrArg Coordinate.e ((M j).family.even v))
    (funext fun j => congrArg Coordinate.h ((M j).family.even v))
  double v := Coordinate.ext (funext fun j => congrArg Coordinate.e ((M j).family.double v))
    (funext fun j => congrArg Coordinate.h ((M j).family.double v))
  addition v w := ⟨funext fun j => ((M j).family.addition v w).square,
    funext fun j => ((M j).family.addition v w).linear⟩
  triple v w z := ⟨funext fun j => ((M j).family.triple v w z).first,
    funext fun j => ((M j).family.triple v w z).second⟩

def pack : Model I ((j : J) → R j) where
  W := curve M
  data := points M
  safe := ⟨fun i => Pi.isUnit_iff.mpr fun j => (M j).safe.single i,
    fun i l ne => Pi.isUnit_iff.mpr fun j => (M j).safe.pair i l ne,
    fun i l ne => Pi.isUnit_iff.mpr fun j => (M j).safe.gap i l ne⟩
  k := coord M
  inv a j := (M j).inv (a j)
  valid a h := funext fun j => (M j).valid (a j) (Pi.isUnit_iff.mp h j)
  family := family_pi M
  admiss v h := Pi.isUnit_iff.mpr fun j => (M j).admiss v h
  agree := {
    single := fun i => Coordinate.ext
      (funext fun j => congrArg Coordinate.e ((M j).agree.single i))
      (funext fun j => congrArg Coordinate.h ((M j).agree.single i))
    pair := fun i l ne => Coordinate.ext
      (funext fun j => congrArg Coordinate.e ((M j).agree.pair i l ne))
      (funext fun j => congrArg Coordinate.h ((M j).agree.pair i l ne)) }

theorem env_pack (j : J) : Pi.evalRingHom R j ∘ (pack M).env = (M j).env := by
  funext a
  cases a <;> rfl

def pr (j : J) (q : Coordinate ((k : J) → R k)) : Coordinate (R j) :=
  ⟨q.e j,q.h j⟩

theorem ladder_pack (j : J) (v : I → ℤ) (n : ℕ) :
    pr j ((Curve.cubic (curve M)).ladder (coord M v) n) =
      (Curve.cubic (M j).W).ladder ((M j).k v) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    conv => lhs; rw [Tate.Cubic.ladder]
    conv => rhs; rw [Tate.Cubic.ladder]
    split
    · rfl
    split
    · rfl
    split
    · rw [←ih (n/2) (by omega)]
      rfl
    · rw [←ih (n/2+1) (by omega),←ih (n/2) (by omega)]
      rfl

theorem gate_pack (j : J) (g : I → ℤ) (x : ℕ → I → ℤ) (z : Marker.Gate) :
    (pack M).gate g x z j = (M j).gate g x z := by
  cases z with
  | step i f =>
    change _ = ((Curve.cubic _).ladder _ (f.m/2+1)).det ((Curve.cubic _).ladder _ (f.m/2))
    rw [←ladder_pack M j,←ladder_pack M j]
    rfl
  | delta | left | right => rfl

open MathProofs.EllipticThreshold.ThetaMarker
theorem total_pack (j : J) (g : I → ℤ) (x : ℕ → I → ℤ) (T : Tree) :
    total ((pack M).gate g x) T j = total ((M j).gate g x) T := by
  change Pi.evalRingHom R j (total _ T) = _
  unfold total product
  simp only [map_list_sum,List.map_map,Function.comp_def,map_list_prod,
    Pi.evalRingHom_apply,gate_pack]

theorem witness {v : (j : J) → R j} {n : ℕ} (h : Height (pack M).env n v) :
    ∃ p : Form (Key I), p.mass ≤ 2^n ∧ ∀ j, p.eval (M j).env = v j := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p,hp,fun j => by rw [←env_pack M j,←Form.map];rfl⟩

end ECDLP.Clear.Model
