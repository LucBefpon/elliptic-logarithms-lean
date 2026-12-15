import Review.formal.RationalPacket
import Review.formal.RootProduct
import Review.formal.GaussSelected

/-!
# Rational scalar Poisson pivots and integral shears
The complex matrix uses rational pairs. Matrix entries and both center
vectors are materialized once per step to avoid recursive recomputation.
-/
namespace ECDLP.Gauss.QPacket
set_option autoImplicit false
open ECDLP.Numerics DLog.RationalInput DLog.Exponentials
open Matrix Complex ECDLP.Gauss.Metric
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix Real

def recip (z : Pair) : Pair :=
  let r := z.1*z.1+z.2*z.2
  (z.1/r,-z.2/r)

theorem value_recip (z : Pair) : value (recip z) = (value z)⁻¹ := by
  apply Complex.ext <;> simp [value,recip,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]

theorem value_i : value (0,1) = I := by apply Complex.ext <;> simp [value]
theorem value_zero : value 0 = 0 := by apply Complex.ext <;> simp [value]
theorem value_sub (x y : Pair) : value (x-y) = value x - value y := by apply Complex.ext <;> simp [value]

variable {d : ℕ} (p : QPacket (Fin d))
abbrev ZMat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

@[noinline] def storeVec (x : Fin d → ℚ) := Vector.ofFn x

def cache : QPacket (Fin d) :=
  let a := storeVec p.a
  let b := storeVec p.b
  ⟨tabulate p.H,a.get,b.get,p.c⟩

theorem cache_eq : p.cache = p := by
  have eq (x : Fin d → ℚ) : (storeVec x).get = x := by funext i;simp [storeVec]
  simp [cache,eq]

def turn (i : Fin d) : QPacket (Fin d) where
  H := let b := recip (p.H i i)
       let s := Function.update (p.H i) i (0,1)
       Matrix.of fun j k =>
         (if j=i ∨ k=i then 0 else p.H j k) - mul b (mul (s j) (s k))
  a := Function.update p.a i (p.b i)
  b := Function.update p.b i (-p.a i)
  c := p.c - p.a i*p.b i

theorem val_turn (i : Fin d) : (p.turn i).val = p.val.flip i := by
  have e (j : Fin d) : value (Function.update (p.H i) i (0,1) j) = side p.val.H i j := by
    by_cases h : j = i
    · simp [h,side,value_i]
    · simp [side,h,val]
  unfold val Packet.flip
  congr 1
  · ext j k : 1
    simp only [turn,Matrix.map_apply,of_apply,value_sub,value_mul,value_recip,e,pivot,
      cut,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,val]
    split <;> simp [value_zero]
  · funext j
    by_cases h : j = i <;> simp [turn,h]
  · funext j
    by_cases h : j = i <;> simp [turn,h]
  · simp [turn]

def rational (K : ZMat d) := K.map (fun a => (a:ℚ))

def diag (K : ZMat d) := fun i => (2:ℚ)⁻¹ * (K i i:ℚ)

def slide (K : ZMat d) : QPacket (Fin d) :=
  let v := (rational K) *ᵥ p.a
  ⟨Matrix.of (fun i j => p.H i j + (0,(K i j:ℚ))),p.a,
    p.b-v+diag K, p.c + (diag K ⬝ᵥ p.a) - p.a ⬝ᵥ v / 2⟩

theorem val_slide (K : ZMat d) : (p.slide K).val = p.val.twist K := by
  unfold val Packet.twist
  congr 1
  · ext i j : 1
    simp only [slide,Matrix.map_apply,of_apply,value_add,shear,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,asC,RingHom.mapMatrix_apply,Int.coe_castRingHom]
    congr 1
    apply Complex.ext <;> simp [value]
  · funext i
    simp [slide,rational,asR,Packet.halfdiag,Packet.diagR,diag,mulVec,dotProduct]
  · simp [slide,rational,asR,Packet.halfdiag,Packet.diagR,diag,mulVec,dotProduct]

theorem root_pos (i : Fin d) (h : p.val.Valid) : 0 < (value (recip (p.H i i))).re := by
  rw [value_recip,Complex.inv_re]
  exact div_pos (h.2.diag i) (Complex.normSq_pos.mpr (h.2.ne i))

theorem root_eq (i : Fin d) (h : p.val.Valid) :
    (value (recip (p.H i i)))^(2⁻¹:ℂ) = p.val.rootFactor i := by
  have e : (value (p.H i i)).arg ≠ π := fun t =>
    (not_lt.mpr (h.2.diag i).le) (arg_eq_pi_iff.mp t).1
  rw [value_recip,Complex.inv_cpow _ _ e,Packet.rootFactor,one_div,one_div]
  rfl

end ECDLP.Gauss.QPacket
