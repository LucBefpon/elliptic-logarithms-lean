import Review.formal.TateReads

/-!
# Local marker identities from a resolved signed family

A resolved weight w never vanishes. The signed value F agrees with it off
the kernel of the represented point map and is zero on the kernel. No
periodicity or normalization of F at the generator is assumed.
-/
namespace ECDLP.Tate
set_option autoImplicit false

section Determinant
variable {K G : Type} [CommRing K] [AddCommGroup G]
  {F : G → K} {k : G → Coordinate K}

structure Signed (F : G → K) (k : G → Coordinate K) : Prop where
  square : ∀ x, (k x).e=F x^2
  det : ∀ x y, (k x).det (k y)=F (x+y)*F (x-y)

namespace Signed
variable (d : Signed F k)
include d

theorem triple (x y z : G) :
    Coordinate.Triple (k x) (k y) (k z) (k (x+y)) (k (x+z)) (k (y+z))
      (k (y-z)) (k (x+y+z)) := by
  constructor
  · simp only [d.det,d.square]
    rw [show x+(y-z)=x+y-z by abel,show x-(y-z)=x+z-y by abel,
      show x+z+y=x+y+z by abel]
    ring
  · simp only [d.det,d.square]
    rw [show x+y+z+y=x+y+(y+z) by abel,show x+y+z-y=x+z by abel,
      show x+y-(y+z)=x-z by abel]
    ring

theorem E (x : G) : Reads.E k x=F (x+x)^2 := d.square _

theorem B (g x : G) : Reads.B k g x=F (x+x)*F (g+g) := by
  rw [Reads.B,d.det,show x+g+(x-g)=x+x by abel,show x+g-(x-g)=g+g by abel]

theorem addition (p q a : G) :
    F (p+q)*F (p-q)*F a^2 =
      F (p+a)*F (p-a)*F q^2-F (q+a)*F (q-a)*F p^2 := by
  rw [←d.det,←d.det,←d.det,←d.square,←d.square,←d.square]
  unfold Coordinate.det
  ring

theorem join (g x y : G) :
    Reads.delta k g x y * F ((x+y)+(x+y)) =
      Reads.left k g x y * F (x+x) + Reads.right k g x y * F (y+y) := by
  have h := d.addition (x+x+(g+g)) (y+y-(g+g)) (g+g)
  rw [show x+x+(g+g)+(y+y-(g+g))=x+y+(x+y) by abel,
    show x+x+(g+g)-(y+y-(g+g))=x-y+(g+g)+(x-y+(g+g)) by abel,
    show x+x+(g+g)+(g+g)=x+(g+g)+(x+(g+g)) by abel,
    add_sub_cancel_right,show y+y-(g+g)=y-g+(y-g) by abel,
    show y-g+(y-g)+(g+g)=y+y by abel,
    show y-g+(y-g)-(g+g)=y-(g+g)+(y-(g+g)) by abel,
    show x+x+(g+g)=x+g+(x+g) by abel] at h
  simp only [Reads.delta,Reads.left,Reads.right,d.E,d.B]
  calc
    _ = F (g+g) * (F (x+y+(x+y))*F (x-y+(g+g)+(x-y+(g+g)))*F (g+g)^2) := by ring
    _ = _ := by rw [h]; ring

end Signed
end Determinant

section Resolved
variable {K G H : Type} [Field K] [AddCommGroup G] [AddCommGroup H]

structure Resolved (C : Cubic K) (k : G → Coordinate K) (p : G →+ H)
    (c : H → H → K) (w F : G → K) : Prop where
  family : Family C k
  signed : Signed F k
  nonzero : ∀ x, w x ≠ 0
  origin : w 0=1
  at_zero : ∀ x, p x=0 → F x=0 ∧ (k x).h=w x^2
  away : ∀ x, p x≠0 → F x=w x
  root : c 0 0=1
  pair : ∀ x y, w (x+y)*w (x-y)=c (p x) (p y) * w x^2 * w y^2

namespace Resolved
variable {C : Cubic K} {k : G → Coordinate K} {p : G →+ H}
  {c : H → H → K} {w F : G → K} (a : Resolved C k p c w F)
include a

theorem F_zero (x : G) : F x=0 ↔ p x=0 := by
  constructor
  · intro h
    by_contra e
    exact a.nonzero x ((a.away x e).symm.trans h)
  · intro h
    exact (a.at_zero x h).1

theorem F_odd (x : G) : F (-x) = -F x := by
  by_cases z : p x=0
  · rw [(a.F_zero x).mpr z,(a.F_zero _).mpr (by simp [z]),neg_zero]
  have nz : F x ≠ 0 := mt (a.F_zero x).mp z
  have eq := a.signed.det 0 x
  rw [zero_add,zero_sub,a.family.zero,Coordinate.det,a.signed.square] at eq
  apply mul_left_cancel₀ nz
  rw [←eq]
  simp [Coordinate.zero,sq]

theorem w_neg (x : G) (h : p x=0) : w (-x)=w x := by
  have eq := a.pair 0 x
  rw [zero_add,zero_sub,map_zero,h,a.root,a.origin] at eq
  apply mul_left_cancel₀ (a.nonzero x)
  rw [eq]
  ring

theorem ordinary (x : G) (m : Nat) :
    F x * C.odd (k x) m = F ((2*m+1) • x) := by
  by_cases z : p x=0
  · rw [(a.F_zero x).mpr z,zero_mul,(a.F_zero _).mpr (by simp [z])]
  have seq := a.family.sequence (fun j => j • x) (zero_smul _ _)
    (fun j => by rw [mul_smul,two_smul])
    (fun j => by rw [show 2*j+1=j+1+j by omega,add_smul])
    (fun j => by rw [add_comm j 1,add_smul,add_sub_cancel_right])
  have reg : Regular (k (1 • x)).e := by
    rw [one_smul,a.signed.square,a.away _ z]
    exact fun _ _ e => mul_left_cancel₀ (pow_ne_zero 2 (a.nonzero x)) e
  have h := seq.signed (F:=fun j => F (j • x)) reg (a.signed.square _)
    (fun j => by
      rw [a.signed.det,←add_smul,show j+1+j=2*j+1 by omega,
        add_comm j 1,add_smul 1 j,add_sub_cancel_right]) m
  simpa only [one_smul] using h

theorem walk (g v : G) :
    (Reads.marker k C g v).Walk (fun j => F (j • (v+v))) := by
  constructor
  · intro j m
    simp only [Reads.marker,Reads.O,←smul_add]
    rw [mul_smul,smul_add j]
    exact a.ordinary _ _
  · intro i j
    simpa only [Reads.marker,add_smul,smul_add] using a.signed.join g (i • v) (j • v)
end Resolved
end Resolved
end ECDLP.Tate
