import Review.formal.GroupWorkLadder
import Review.formal.GroupWorkDense

/-!
Constructing the defining vectors and curve coefficients. Every
coordinate is filled explicitly before the auxiliary point test.
-/
namespace ECDLP.GroupReduction.Work.Setup
open Trace Formula WeierstrassCurve

variable {R : Type*} [CommRing R] {K : Type*} [Field K] {E : Engine R} {a m n : ℕ}

def embed (E : Engine R) (c : Vector R (n+1)) (x : R) : Bill (Block c) :=
  Engine.form fun i => if 0=i then Bill.atom x 1 else E.zero

lemma embed_bound (h : Prices E a m) (c : Vector R (n+1)) (x : R) :
    Within (embed E c x) (algebraMap R (Block c) x) ((n+1)*(a+4)) := by
  apply Engine.form_bound
  intro i
  rw [Algebra.algebraMap_eq_smul_one,Block.get_smul,Block.get_one,smul_eq_mul]
  split
  · rw [mul_one]
    exact (Within.atom ..).weaken h.pos
  · rw [mul_zero]
    exact h.zero

def baseChange (E : Engine R) (c : Vector R (n+1)) (W : WeierstrassCurve R) :
    Bill (WeierstrassCurve (Block c)) :=
  ((embed E c W.a₁).next fun a₁ =>
   (embed E c W.a₂).next fun a₂ =>
   (embed E c W.a₃).next fun a₃ =>
   (embed E c W.a₄).next fun a₄ =>
   (embed E c W.a₆).map fun a₆ => ⟨a₁,a₂,a₃,a₄,a₆⟩).pay 8

lemma baseChange_bound (h : Prices E a m) (c : Vector R (n+1)) (W : WeierstrassCurve R) :
    Within (baseChange E c W) (W.map (algebraMap R (Block c))) (5*((n+1)*(a+4))+8) := by
  unfold baseChange
  refine Within.weaken (Within.pay
    (Within.next (embed_bound h c W.a₁)
    (Within.next (embed_bound h c W.a₂)
    (Within.next (embed_bound h c W.a₃)
    (Within.next (embed_bound h c W.a₄)
    ((embed_bound h c W.a₆).map _))))) 8) (by omega)

def root (E : Engine R) (c : Vector R (n+1)) : Bill (Block c) :=
  E.zero.next fun z =>
   (E.block c).zero.next fun y =>
   (E.block c).one.next fun x => E.hornerStep z y x

def rootTime (n a m : ℕ) := a+(16*(n+1)*a+(16*(n+1)*a+16*(n+1)*m))

lemma root_bound (h : Prices E a m) (c : Vector R (n+1)) :
    Within (root E c) (Block.root c) (rootTime n a m) := by
  have lift := Engine.block_prices h c
  unfold root
  refine Within.next h.zero (Within.next lift.zero
    (Within.next lift.one ((Engine.hornerStep_bound h ..).result ?_)))
  rw [zero_smul,zero_add,Block.root]

def c0 (W : WeierstrassCurve R) (z : R) : Formula R :=
  ref z*ref z*ref z + ref W.a₂*(ref z*ref z)+ref W.a₄*ref z+ref W.a₆

def c1 (W : WeierstrassCurve R) (z : R) : Formula R := -(ref W.a₁*ref z+ref W.a₃)

def rule (E : Engine R) (W : WeierstrassCurve R) (z : R) : Bill (Vector R 2) :=
  (((c0 W z).run E).next fun x => ((c1 W z).run E).map fun y => #v[x,y]).pay 4

lemma rule_bound (h : Prices E a m) (W : WeierstrassCurve R) (z : R) :
    Within (rule E W z) #v[z^3+W.a₂*z^2+W.a₄*z+W.a₆,-(W.a₁*z+W.a₃)]
      (64*(m+4)) := by
  have x := Formula.bound h (c0 W z) (target:=z^3+W.a₂*z^2+W.a₄*z+W.a₆) (n:=24)
    (by simp [c0,pow_succ]) (by simp [c0])
  have y := Formula.bound h (c1 W z) (target:=-(W.a₁*z+W.a₃)) (n:=24)
    (by simp [c1]) (by simp [c1])
  exact ((Within.next x (y.map _)).pay 4).weaken (by omega)

def normalize (l : ℕ) (u : Block (Dense.truncation K l)) : Bill (Vector K (l^2-2+1)) :=
  let t := (u.get ⟨l^2-1,by omega⟩)⁻¹
  (Bill.tabulate (l^2-2+1) fun i => .atom (-(u.get ⟨i.val,by omega⟩)*t) 4).pay 6

def relation (W : Affine K) (l : ℕ) : Bill (Vector K (l^2-2+1)) :=
  let C := Dense.truncation K l
  let E := Engine.ground K
  ((baseChange E C W).next fun V =>
   (root E C).next fun x =>
   (AuxPair.pair (E.block C) V x l).next fun u =>
   normalize l (u 1)).pay (8*(l^2+1))

lemma relation_bound (W : Affine K) {l : ℕ} (pos : 0<l) :
    Within (relation W l) (Dense.relation W l) (2^18*(l^2+1)^3) := by
  let C := Dense.truncation K l
  have price := Engine.ground_prices K
  have lifted := Engine.block_prices price C
  have normalized : Within (normalize l (Dense.packed W l)) (Dense.relation W l)
      (6+(l^2-2+1)*(4+4)) :=
    (tabulate_bound (fun _ => Within.atom _ 4)).pay 6
  simp only [relation]
  refine Within.weaken (Within.pay
    (Within.next (baseChange_bound price C W) (Within.next (root_bound price C)
    (Within.next (AuxPair.pair_bound lifted _ _ _ pos) normalized))) _) ?_
  have cap := Nat.sub_le (l^2) 2
  unfold rootTime
  nlinarith only [cap,Nat.zero_le (l^2),Nat.zero_le (l^4),Nat.zero_le (l^6)]

end ECDLP.GroupReduction.Work.Setup
