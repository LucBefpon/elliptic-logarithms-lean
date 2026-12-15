import Review.formal.RAMRat

/-!
# Bit sizes and powers on represented registers
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}
variable {x y : ι → ℤ}
variable {p q : ι → ℚ}

theorem encI_size (a : ℤ) : (encI a).size ≤ 2*bits a.natAbs+3 := by
  have t := bits_monotone (show a.toNat ≤ a.natAbs by omega)
  have u := bits_monotone (show (-a).toNat ≤ a.natAbs by omega)
  simp only [encI,Data.size_pair,Data.size_n]
  omega

theorem encQ_size (a : ℚ) :
    (encQ a).size ≤ 2*bits a.num.natAbs+bits a.den+5 := by
  have := encI_size a.num
  simp only [encQ,Data.size_pair,Data.size_n]
  omega

theorem poly_encI {s : Scale ι} (h : Poly s (fun i => bits (x i).natAbs)) :
    Poly s (fun i => (encI (x i)).size) :=
  (((Bound.lit s.poly 2).mul h).add (Bound.lit _ 3)).down (fun _ => encI_size _)

theorem poly_encQ {s : Scale ι} (h : Poly s (fun i => bits (p i).num.natAbs))
    (b : Poly s (fun i => bits (p i).den)) : Poly s (fun i => (encQ (p i)).size) :=
  ((((Bound.lit s.poly 2).mul h).add b).add (Bound.lit _ 5)).down (fun _ => encQ_size _)

theorem bits_pow (a n : ℕ) : bits (a^n) ≤ bits a*n+1 := by
  apply bits_upper
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.le_succ a).trans (Parameters.floor a)) n

theorem IntE.pow (a : IntE e x) (k : NatE e u) (h : Poly e.s u) :
    IntE e (fun i => (x i)^(u i)) := by
  let y := fun i j => encI ((x i)^j)
  have r : ShortStates e u y := by
    apply poly_encI (x:=fun j => (x (row j))^(col j))
    refine (poly_pull ((a.natAbs.width.mul h).add (Bound.lit _ 1)) row).down ?_
    intro j
    rw [Int.natAbs_pow]
    exact (bits_pow _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (col_lt j).le) _)
  have s : Build e (fun i => y i 0) :=
    (IntE.lit e 1).congr (y:=fun i => (x i)^0) fun _ => (pow_zero _).symm
  apply Build.fold k h.time y s r
  have g : IntE (visit k r) (fun j => (x (row j))^(col j)) := visit_state k r
  exact (g.mul (a.lift (visit_over k r))).congr
    (y:=fun j => (x (row j))^(col j+1)) fun _ => (pow_succ _ _).symm

theorem RatE.pow (a : RatE e p) (k : NatE e u) (h : Poly e.s u) :
    RatE e (fun i => (p i)^(u i)) := by
  apply RatE.parts
  · simp only [Rat.num_pow]
    exact a.num.pow k h
  · simp only [Rat.den_pow]
    exact a.den.pow k h

theorem RatE.zpow (a : RatE e p) (k : IntE e x) (h : Poly e.s (fun i => (x i).natAbs)) :
    RatE e (fun i => (p i)^(x i)) := by
  have r := a.pow k.natAbs h
  apply (RatE.ite _ (k.lt (IntE.lit e 0)) r.inv r).congr
  intro i
  by_cases l : x i < 0
  · rw [ite_eq_left l,←zpow_natCast,show ((x i).natAbs:ℤ) = -x i by omega,zpow_neg,inv_inv]
  · rw [ite_eq_right l,←zpow_natCast,show ((x i).natAbs:ℤ) = x i by omega]

theorem NatE.pow_lit (a : NatE e u) (k : ℕ) : NatE e (fun i => (u i)^k) :=
  a.pow (NatE.lit _ k) (Bound.lit _ k)

theorem IntE.pow_lit (a : IntE e x) (k : ℕ) : IntE e (fun i => (x i)^k) :=
  a.pow (NatE.lit _ k) (Bound.lit _ k)

theorem RatE.pow_lit (a : RatE e p) (k : ℕ) : RatE e (fun i => (p i)^k) :=
  a.pow (NatE.lit _ k) (Bound.lit _ k)

end ECDLP.RAM

