import Review.formal.TateCube

/-!
# Integration of the cube law along a cyclic orbit

This is the field-generic two-sided recurrence of MathProofs.ThetaWalk,
used with the general Weierstrass model. The potentially long recurrence
is only a proof device. The public normalization will use no secret scalar.
-/
namespace ECDLP.Tate
set_option autoImplicit false
variable {K : Type} [Field K]

namespace Orbit
structure Conditions (D : Int → Int → K) : Prop where
  nz : ∀ j k, D j k≠0
  base : ∀ j, D j 0=1
  sign : ∀ j, D 0 j^2=1
  even : ∀ j k, D j (-k)=D j k
  cube : ∀ j k, D j (k+1)*D j (k-1)*D k 1^2=D (j+k) 1*D (j-k) 1*D j k^2

private def step (s : Nat → K) (u : K) : Nat → K
  | 0 => 1
  | 1 => u
  | k+2 => s (k+1) * step s u (k+1)^2 / step s u k

private theorem step_ok (s : Nat → K) (u : K) (sn : ∀ j, s j≠0) (un : u≠0) (k : Nat) :
    step s u k ≠ 0 ∧ step s u (k+1)≠0 ∧
    step s u (k+2)*step s u k=s (k+1)*step s u (k+1)^2 := by
  have aux (j : Nat) (a : step s u j ≠ 0) :
      step s u (j+2)*step s u j=s (j+1)*step s u (j+1)^2 := by
    rw [step,div_mul_cancel₀ _ a]
  induction k with
  | zero =>
    have z : step s u 0≠0 := one_ne_zero
    exact ⟨z,un,aux 0 z⟩
  | succ k ih =>
    have nz : step s u (k+2)≠0 := by
      rw [step]
      exact div_ne_zero (mul_ne_zero (sn _) (pow_ne_zero _ ih.2.1)) ih.1
    exact ⟨ih.2.1,nz,aux _ ih.2.1⟩

def seq (D : Int → Int → K) (z : Int) : K :=
  if 0≤z then step (fun k=>D k 1) 1 z.toNat
  else step (fun k=>D (-(k:Int)) 1) (D 0 1) (-z).toNat

variable {D : Int → Int → K}

theorem start : seq D 0=1 := rfl
theorem next : seq D 1=1 := rfl

private theorem pos (k : Nat) :
    seq D k = step (fun j=>D j 1) 1 k := by
  rw [seq,ite_eq_left (by omega),Int.toNat_natCast]

private theorem neg (k : Nat) :
    seq D (-(k:Int)) = step (fun j=>D (-(j:Int)) 1) (D 0 1) k := by
  cases k with
  | zero => exact start
  | succ k => rw [seq,ite_eq_right (by omega),Int.neg_neg,Int.toNat_natCast]

namespace Conditions
variable (h : Conditions D)
include h

theorem nonzero (j : Int) : seq D j≠0 := by
  by_cases s : 0≤j
  · rw [←Int.toNat_of_nonneg s,pos]
    exact (step_ok (fun k=>D k 1) 1 (fun k=>h.nz _ _) one_ne_zero _).1
  · rw [show j= -((-j).toNat:Int) by omega,neg]
    exact (step_ok (fun k=>D (-(k:Int)) 1) (D 0 1) (fun k=>h.nz _ _) (h.nz _ _) _).1

theorem adjacent (j : Int) : seq D (j+1)*seq D (j-1)=D j 1*seq D j^2 := by
  by_cases z : j=0
  · subst j
    rw [zero_add,zero_sub,Orbit.next,start,show seq D (-1)=D 0 1 by rfl]
    ring
  by_cases s : 0<j
  · obtain ⟨k,e⟩ : ∃ k : Nat, j=((k+1:Nat):Int) := ⟨(j-1).toNat,by omega⟩
    rw [e,show ((k+1:Nat):Int)+1=((k+2:Nat):Int) by omega,
        show ((k+1:Nat):Int)-1=(k:Int) by omega,pos,pos,pos]
    exact (step_ok (fun l=>D l 1) 1 (fun l=>h.nz _ _) one_ne_zero k).2.2
  · obtain ⟨k,e⟩ : ∃ k : Nat, j= -((k+1:Nat):Int) := ⟨(-j-1).toNat,by omega⟩
    rw [e,show -((k+1:Nat):Int)+1= -(k:Int) by omega,
        show -((k+1:Nat):Int)-1= -((k+2:Nat):Int) by omega,neg,neg,neg,mul_comm]
    exact (step_ok (fun l=>D (-(l:Int)) 1) (D 0 1) (fun l=>h.nz _ _) (h.nz _ _) k).2.2

private def Pair (D : Int → Int → K) (j k : Int) : Prop :=
  seq D (j+k) * seq D (j-k) = D j k * seq D j ^ 2 * seq D k ^ 2

private theorem advance (j k : Int) (prev : Pair D j (k-1)) (mid : Pair D j k) :
    Pair D j (k+1) := by
  unfold Pair at *
  apply mul_left_cancel₀ (mul_ne_zero (h.nonzero (j+(k-1))) (h.nonzero (j-(k-1))))
  calc
    _ = (seq D ((j+k)+1) * seq D ((j+k)-1)) *
        (seq D ((j-k)+1) * seq D ((j-k)-1)) := by
      rw [show j+(k-1)=j+k-1 by omega,show j-(k-1)=j-k+1 by omega,
        show j+(k+1)=j+k+1 by omega,show j-(k+1)=j-k-1 by omega]
      ring
    _ = D (j+k) 1 * D (j-k) 1 * (seq D (j+k)*seq D (j-k))^2 := by
      rw [h.adjacent,h.adjacent]; ring
    _ = (D (j+k) 1 * D (j-k) 1 * D j k ^ 2) * seq D j^4 * seq D k^4 := by
      rw [mid]; ring
    _ = D j (k+1) * D j (k-1) * seq D j^4 * (seq D (k+1)*seq D (k-1))^2 := by
      rw [←h.cube,h.adjacent]; ring
    _ = _ := by rw [prev]; ring

private theorem nat_pair (j : Int) (k : Nat) : Pair D j k := by
  have aux (l : Nat) : Pair D j l ∧ Pair D j (l+1:Nat) := by
    induction l with
    | zero =>
      simp only [Pair,Int.natCast_zero,Nat.zero_add,Int.natCast_one,Int.add_zero,Int.sub_zero,
        h.base,start,Orbit.next,h.adjacent]
      constructor <;> ring
    | succ m ih =>
      refine ⟨ih.2,?_⟩
      rw [Int.natCast_succ (m+1)]
      exact h.advance j _ (by rw [show ((m+1:Nat):Int)-1=(m:Int) by omega];exact ih.1) ih.2
  exact (aux k).1

theorem integrated (j k : Int) :
    seq D (j+k) * seq D (j-k) = D j k * seq D j ^ 2 * seq D k ^ 2 := by
  by_cases sign : 0≤k
  · rw [←Int.toNat_of_nonneg sign]; exact h.nat_pair j _
  obtain ⟨u,e⟩ : ∃ u : Nat, k= -(u:Int) := ⟨(-k).toNat,by omega⟩
  have at0 := h.nat_pair 0 u
  rw [Pair,zero_add,zero_sub,start] at at0
  have neg : seq D (-(u:Int)) = D 0 u * seq D u := by
    apply mul_left_cancel₀ (h.nonzero u)
    rw [at0]; ring
  have sq : seq D (-(u:Int))^2 = seq D u^2 := by
    rw [neg,mul_pow,h.sign,one_mul]
  rw [e,sub_neg_eq_add,←sub_eq_add_neg,sq,h.even,mul_comm]
  exact h.nat_pair j u

end Conditions
end Orbit

namespace Secants
variable {H : Type} [AddCommGroup H] [DecidableEq K] [DecidableEq H]
  {C : Cubic K} {k : H → Coordinate K} {Y : H → K} (d : Secants C k Y)

def along (k : H → Coordinate K) (Y : H → K) (P : H) (i j : Int) :=
  diff k Y (i • P) (j • P)

include d in
theorem conditions (P : H) : Orbit.Conditions (along k Y P) where
  nz _ _ := d.ne _ _
  base j := by rw [along,zero_smul,d.base]
  sign j := by rw [along,zero_smul,d.sign]
  even i j := by rw [along,along,neg_smul,d.neg_last]
  cube i j := by
    simp only [along,add_smul,sub_smul]
    exact d.cube _ _ _
end Secants
end ECDLP.Tate
