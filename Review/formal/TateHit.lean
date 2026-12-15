import Review.formal.TateSigned

/-!
# Nonvanishing on the marked fibre

At a hit the two shifted arguments x+g and g−y map to the same point.
The resolved multiplication at that pair proves the exact relative
weight of the parent. This also handles the sign of the right child.
-/
namespace ECDLP.Tate.Resolved
set_option autoImplicit false
variable {K G H : Type} [Field K] [AddCommGroup G] [AddCommGroup H]
  {C : Cubic K} {k : G → Coordinate K} {p : G →+ H}
  {c : H → H → K} {w F : G → K} (a : Resolved C k p c w F)
include a

theorem multiple (x : G) (h : p x=0) (j : Nat) : w (j • x)=w x^(j*j) := by
  have aux (n : Nat) : w (n • x)=w x^(n*n) ∧ w ((n+1) • x)=w x^((n+1)*(n+1)) := by
    induction n with
    | zero => simp [a.origin]
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have e := a.pair ((n+1) • x) x
      rw [map_nsmul,h,smul_zero,a.root,one_mul,ih.2,
        show (n+1) • x+x=(n+1+1) • x by simp [add_smul],
        show (n+1) • x-x=n • x by simp [add_smul]] at e
      apply mul_right_cancel₀ (a.nonzero (n • x))
      rw [e,ih.1,←pow_mul,←pow_add,←pow_add]
      congr 1
      ring
  exact (aux j).1

theorem special (x : G) (h : p x=0) (m : Nat) :
    w x * C.odd (k x) m = ((2*m+1:Nat):K)*w ((2*m+1) • x) := by
  have hc : k x=⟨0,w x^2⟩ := by
    apply Coordinate.ext
    · simp [a.signed.square,(a.F_zero x).mpr h]
    · exact (a.at_zero x h).2
  rw [hc,C.odd_at_zero,a.multiple x h,Cubic.g_eq,pow_succ (w x) (2*Cubic.g m),pow_mul]
  ring

theorem cross (g x y : G) (hx : p x=0) (hy : p y=0) (hg : p g≠0)
    (hd : p (g+g)≠0) :
    F (x-y+(g+g))*w (x+y) = c (p g) (p g)*F (x+g)^2*F (g-y)^2 := by
  have h := a.pair (x+g) (g-y)
  rw [show x+g+(g-y)=x-y+(g+g) by abel,show x+g-(g-y)=x+y by abel,
    show p (x+g)=p g by simp [hx],show p (g-y)=p g by simp [hy]] at h
  rw [a.away _ (by rw [map_add,map_sub,hx,hy,sub_zero,zero_add]; exact hd),
    a.away _ (by simp [hx,hg]),a.away _ (by simp [hy,hg])]
  exact h

theorem delta (g x y : G) :
    Reads.delta k g x y =
      F (x+x-(y+y)+(g+g+(g+g))) * F (g+g) * F (g+g)^2 := by
  rw [Reads.delta,a.signed.B,a.signed.E]
  congr 3
  abel

theorem left (g x y : G) :
    Reads.left k g x y =
      F (x+x+(g+g+(g+g))) * F (g+g) * F (g+g-(y+y))^2 := by
  rw [Reads.left,a.signed.B,a.signed.E,
    show x+(g+g)+(x+(g+g))=x+x+(g+g+(g+g)) by abel,
    show y-g+(y-g)=-(g+g-(y+y)) by abel,a.F_odd,neg_sq]

theorem right (g x y : G) :
    Reads.right k g x y =
      F (0-(y+y)+(g+g+(g+g))) * F (g+g) * F (x+x+(g+g))^2 := by
  rw [Reads.right,a.signed.B,a.signed.E,
    show y-(g+g)+(y-(g+g))=-(0-(y+y)+(g+g+(g+g))) by abel,
    show x+g+(x+g)=x+x+(g+g) by abel,a.F_odd]
  ring

theorem good (g x y : G) (hx : p (x+x)=0) (hy : p (y+y)=0) (hg : p (g+g)≠0)
    (hd : p (g+g+(g+g))≠0) : Reads.delta k g x y ≠ 0 := by
  rw [a.delta]
  have nz := mt (a.F_zero (g+g)).mp hg
  refine mul_ne_zero (mul_ne_zero ?_ nz) (pow_ne_zero _ nz)
  rw [Ne,a.F_zero,map_add,map_sub,hx,hy,sub_zero,zero_add]
  exact hd

theorem at_left (g x y : G) (hx : p (x+x)=0) (hy : p (y+y)=0) (hg : p (g+g)≠0)
    (hd : p (g+g+(g+g))≠0) :
    Reads.left k g x y*w (x+x)=Reads.delta k g x y*w (x+x+(y+y)) := by
  have h := a.cross (g+g) (x+x) 0 hx (map_zero _) hg hd
  rw [sub_zero,add_zero,sub_zero] at h
  rw [a.left,a.delta]
  calc
    _ = (F (x+x+(g+g+(g+g))) * w (x+x))*F (g+g)*F (g+g-(y+y))^2 := by ring
    _ = (F (x+x-(y+y)+(g+g+(g+g)))*w (x+x+(y+y)))*F (g+g)*F (g+g)^2 := by
      rw [h,a.cross _ _ _ hx hy hg hd]; ring
    _ = _ := by ring

theorem at_right (g x y : G) (hx : p (x+x)=0) (hy : p (y+y)=0) (hg : p (g+g)≠0)
    (hd : p (g+g+(g+g))≠0) :
    Reads.right k g x y*w (y+y)=Reads.delta k g x y*w (x+x+(y+y)) := by
  have h := a.cross (g+g) 0 (y+y) (map_zero _) hy hg hd
  rw [zero_add,zero_add] at h
  rw [a.right,a.delta]
  calc
    _ = (F (0-(y+y)+(g+g+(g+g))) * w (y+y))*F (g+g)*F (x+x+(g+g))^2 := by ring
    _ = (F (x+x-(y+y)+(g+g+(g+g)))*w (x+x+(y+y)))*F (g+g)*F (g+g)^2 := by
      rw [h,a.cross _ _ _ hx hy hg hd]; ring
    _ = _ := by ring

theorem hit (g v : G) (z : p (v+v)=0) (hg : p (g+g)≠0) (hd : p (g+g+(g+g))≠0) :
    (Reads.marker k C g v).Hit (fun j => w (j • (v+v))) := by
  have zz (j : Nat) : p (j • v + j • v)=0 := by rw [←smul_add,map_nsmul,z,smul_zero]
  constructor
  · intro j
    exact a.nonzero _
  · intro i j
    exact a.good _ _ _ (zz i) (zz j) hg hd
  · intro j m
    simp only [Reads.marker,Reads.O,←smul_add]
    rw [mul_smul,smul_add j]
    exact a.special _ (zz j) _
  · intro i j
    rw [add_smul]
    simpa only [Reads.marker,smul_add] using a.at_left g _ _ (zz i) (zz j) hg hd
  · intro i j
    rw [add_smul]
    simpa only [Reads.marker,smul_add] using a.at_right g _ _ (zz i) (zz j) hg hd

end ECDLP.Tate.Resolved
