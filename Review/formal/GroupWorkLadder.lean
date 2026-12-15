import Review.formal.GroupWorkFormula
import Review.formal.GroupTraceLadder

/-!
The denominator ladder as actual ring expressions. The implementation
may recompute a shared subtree. Its full recursion still fits l² nodes.
-/
namespace ECDLP.GroupReduction.Work.AuxPair
open Trace Formula WeierstrassCurve

variable {R : Type*} [CommRing R] {a m : ℕ} {E : Engine R}

def s (u v : Fin 2 → R) := ref (u 0)*ref (v 0)
def t (u v : Fin 2 → R) := ref (u 0)*ref (v 1)+ref (u 1)*ref (v 0)
def z (u v : Fin 2 → R) := ref (u 1)*ref (v 1)

def b2 (W : WeierstrassCurve R) := ref W.a₁*ref W.a₁+4*ref W.a₂
def b4 (W : WeierstrassCurve R) := 2*ref W.a₄ + ref W.a₁*ref W.a₃
def b6 (W : WeierstrassCurve R) := ref W.a₃*ref W.a₃+4*ref W.a₆
def b8 (W : WeierstrassCurve R) := ref W.a₁*ref W.a₁*ref W.a₆ + 4*ref W.a₂*ref W.a₆ -
  ref W.a₁*ref W.a₃*ref W.a₄ + ref W.a₂*(ref W.a₃*ref W.a₃)-ref W.a₄*ref W.a₄

def h0 (W : WeierstrassCurve R) (u v : Fin 2 → R) :=
  s u v*s u v - b4 W*(s u v*z u v) - b6 W*(t u v*z u v) - b8 W*(z u v*z u v)
def h1 (W : WeierstrassCurve R) (u v : Fin 2 → R) :=
  2*(t u v*s u v) + b2 W*(s u v*z u v) + b4 W*(t u v*z u v) + b6 W*(z u v*z u v)
def h2 (u v : Fin 2 → R) := t u v*t u v - 4*(s u v*z u v)

lemma v0 (W : WeierstrassCurve R) (u v : Fin 2 → R) :
    (h0 W u v).value = kum W (sym u v) 0 := by
  simp [h0,s,t,z,b4,b6,b8,kum,sym,b₄,b₆,b₈,pow_two]

lemma v1 (W : WeierstrassCurve R) (u v : Fin 2 → R) :
    (h1 W u v).value = kum W (sym u v) 1 := by
  simp [h1,s,t,z,b2,b4,b6,kum,sym,b₂,b₄,b₆,pow_two]

lemma v2 (W : WeierstrassCurve R) (u v : Fin 2 → R) :
    (h2 u v).value = kum W (sym u v) 2 := by
  simp [h2,s,t,z,kum,sym]

def output (E : Engine R) (f g : Formula R) : Bill (Fin 2 → R) :=
  (f.run E).next fun x => (g.run E).map fun y => ![x,y]

lemma output_bound (h : Prices E a m) (f g : Formula R) {x y : R}
    (hf : f.value=x) (hg : g.value=y) (nf : f.nodes ≤ 256) (ng : g.nodes ≤ 256) :
    Within (output E f g) ![x,y] (512*(m+4)) :=
  (Within.next (bound h f hf nf) ((bound h g hg ng).map _)).weaken (by omega)

def dbl (E : Engine R) (W : WeierstrassCurve R) (u : Fin 2 → R) :=
  output E (h0 W u u) (h1 W u u)

def next (E : Engine R) (W : WeierstrassCurve R) (x : R) (u v : Fin 2 → R) :=
  output E (h1 W u v-h2 u v*ref x) (h2 u v)

lemma dbl_bound (h : Prices E a m) (W : WeierstrassCurve R) (u : Fin 2 → R) :
    Within (dbl E W u) (Ladder.dbl W u) (512*(m+4)) :=
  output_bound h _ _ (v0 W u u) (v1 W u u)
    (by simp [h0,s,t,z,b4,b6,b8]) (by simp [h1,s,t,z,b2,b4,b6])

lemma next_bound (h : Prices E a m) (W : WeierstrassCurve R) (x : R) (u v : Fin 2 → R) :
    Within (next E W x u v) (Ladder.next W x u v) (512*(m+4)) := by
  refine output_bound h _ _ ?_ (v2 W u v) ?_ ?_
  · rw [value_sub,value_mul,value_ref,v1,v2 W]
  · simp [h1,h2,s,t,z,b2,b4,b6]
  · simp [h2,s,t,z]

def pair (E : Engine R) (W : WeierstrassCurve R) (x : R) (n : ℕ) : Bill (Fin 2 → R) :=
  if n=0 then output E 1 0
  else if n=1 then (output E (ref x) 1).pay 16
  else if n%2=0 then ((pair E W x (n/2)).next (dbl E W)).pay 16
  else ((pair E W x (n/2+1)).next fun u =>
    (pair E W x (n/2)).next (next E W x u)).pay 16
termination_by n
decreasing_by all_goals omega

lemma pair_bound (h : Prices E a m) (W : WeierstrassCurve R) (x : R) :
    ∀ n, 0<n → Within (pair E W x n) (Ladder.pair W x n) (n^2*(1024*(m+4))) := by
  apply Ladder.induction
  · rw [pair,ite_eq_right (by decide),ite_eq_left rfl,Ladder.pair_one]
    exact ((output_bound h (ref x) 1 rfl rfl (by simp) (by simp)).pay 16).weaken (by omega)
  · intro j hj ih
    rw [pair,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      show 2*j/2=j by omega,Ladder.pair_even W x hj]
    refine Within.weaken ((Within.next ih (dbl_bound h ..)).pay 16) ?_
    have le := Nat.mul_le_mul_right (1024*(m+4))
      (show j^2+1 ≤ (2*j)^2 by nlinarith)
    rw [Nat.succ_mul] at le
    apply le_trans _ le
    linarith only [Nat.zero_le m]
  · intro j hj ihu ihv
    rw [pair,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      show (2*j+1)/2=j by omega,Ladder.pair_odd W x hj]
    refine Within.weaken ((Within.next ihu (Within.next ihv (next_bound h ..))).pay 16) ?_
    have le := Nat.mul_le_mul_right (1024*(m+4))
      (show (j+1)^2+j^2+1 ≤ (2*j+1)^2 by nlinarith)
    rw [Nat.succ_mul ((j+1)^2+j^2),Nat.add_mul ((j+1)^2)] at le
    apply le_trans _ le
    linarith only [Nat.zero_le m]

end ECDLP.GroupReduction.Work.AuxPair
