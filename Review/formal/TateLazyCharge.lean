import Review.formal.TateLazyJoin

/-!
# Arithmetic charge for the signed traversal
A frame reserves a table of the current vector, its support and the seven
returned quadruples. At most two linear searches through the support
occur before choosing the children. The quadratic overhead allows the
implementation of membership by a linear scan.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open ECDLP.Tate.Lattice Clear
variable {K I : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq I]

def overhead (m t : Nat) := 512*(m+1)^2*t
def slots (m : Nat) := 8*m+96
def unit (m t : Nat) := overhead m t+4*4^79*t
def bound (m t k : Nat) := 8^k*unit m t
def live (m s k : Nat) := s+slots m*(k+1)+321

structure Costed (m t s k : Nat) (x : Four K) where
  val : Four K
  exact : val=x
  time : Nat
  space : Nat
  time_le : time≤bound m t k
  space_le : space≤live m s k

namespace Costed
variable {m t s k : Nat} {x y z u v w r : Four K}

def cast (e : x=y) (a : Costed m t s k x) : Costed m t s k y :=
  {a with exact := a.exact.trans e}

def bottom (E : Key I → K) (ht : 1≤t) (s m k : Nat)
    {a : I → Int} {l : Nat} (u : Ready a l) (h : l≤2) (e : l≤k+2) :
    Costed m t s k (leaf E (pad u e)) := by
  let p := terminalCode E u
  refine ⟨value p,unpad E u e,overhead m t+elapsed p t,slots m+peak p s,?_,?_⟩
  · have z : 3*(8+9*l)+1≤79 := by omega
    have y := duration p t ht
    apply le_trans _ (Nat.le_mul_of_pos_left (unit m t) (show 0<8^k by positivity))
    exact Nat.add_le_add_left (y.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) z)))) _
  have p' := Lazy.space p s
  have v := Nat.le_mul_of_pos_right (slots m) (by omega : 0<k+1)
  unfold live
  omega

def join (ht : 1≤t) (x' : Costed m t s k x) (y' : Costed m t s k y)
    (z' : Costed m t s k z) (u' : Costed m t s k u) (v' : Costed m t s k v)
    (w' : Costed m t s k w) (r' : Costed m t s k r) :
    Costed m t s (k+1) (combine x y z u v w r) := by
  let p := joinCode x'.val y'.val z'.val u'.val v'.val w'.val r'.val
  let a := x'.time+y'.time+z'.time+u'.time+v'.time+w'.time+r'.time
  let b := max (max (max x'.space y'.space) (max z'.space u'.space))
    (max v'.space (max w'.space r'.space))
  refine ⟨value p,?_,overhead m t+elapsed p t+a,slots m+max b (peak p 1),?_,?_⟩
  · rw [join_eq,x'.exact,y'.exact,z'.exact,u'.exact,v'.exact,w'.exact,r'.exact]
  · have c : a≤7*bound m t k := by
      have := x'.time_le
      have := y'.time_le
      have := z'.time_le
      have := u'.time_le
      have := v'.time_le
      have := w'.time_le
      have := r'.time_le
      unfold a
      omega
    have l : overhead m t+elapsed p t≤unit m t :=
      Nat.add_le_add_left ((duration p t ht).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide : 4^25≤4^79)))) _
    have j : unit m t≤bound m t k := Nat.le_mul_of_pos_left _ (by positivity)
    have e : bound m t (k+1)=8*bound m t k := by rw [bound,bound,pow_succ',mul_assoc]
    omega
  · have e : b≤live m s k :=
      max_le (max_le (max_le x'.space_le y'.space_le) (max_le z'.space_le u'.space_le))
        (max_le v'.space_le (max_le w'.space_le r'.space_le))
    have l := Lazy.space p 1
    unfold live at *
    rw [Nat.mul_succ]
    omega

end Costed
end ECDLP.Tate.Schedule.Lazy
