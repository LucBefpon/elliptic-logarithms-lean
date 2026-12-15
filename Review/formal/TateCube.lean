import Review.formal.TateKernel

/-!
# Cube law for a resolved abscissa difference in arbitrary characteristic

The singular cases are handled by the ordinate-product identity. In
particular no divide-by-two or sign-distinguishing step is required.
-/
namespace ECDLP.Tate.Secants
set_option autoImplicit false
variable {K H : Type} [Field K] [AddCommGroup H] [DecidableEq K] [DecidableEq H]
  {C : Cubic K} {k : H → Coordinate K} {Y : H → K} (d : Secants C k Y)

def Cube (k : H → Coordinate K) (Y : H → K) (a b c : H) : Prop :=
  diff k Y a (b+c)*diff k Y a (b-c)*diff k Y b c^2 =
  diff k Y (a+b) c*diff k Y (a-b) c*diff k Y a b^2

include d

private theorem ordinary (a b c : H) (p : (k a).det (k (b+c))≠0)
    (m : (k a).det (k (b-c))≠0) : Cube k Y a b c := by
  have eq : (k a).det (k (b+c)) * (k a).det (k (b-c)) * diff k Y b c^2 =
      (k (a+b)).det (k c) * (k (a-b)).det (k c) * diff k Y a b^2 := by
    rw [d.factors,←cyclic C (k a) (k b) (k c),←d.factors]
    unfold Coordinate.det
    ring
  have n := mul_ne_zero (mul_ne_zero p m) (pow_ne_zero 2 (d.ne b c))
  rw [eq] at n
  have p' : (k (a+b)).det (k c)≠0 := fun e => n (by rw [e,zero_mul,zero_mul])
  have m' : (k (a-b)).det (k c)≠0 := fun e => n (by rw [e,mul_zero,zero_mul])
  rw [Cube,Canonical.regular p,Canonical.regular m,Canonical.regular p',Canonical.regular m']
  exact eq

private theorem special {a b c : H} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hit : a=b+c) : Cube k Y a b c := by
  have sep : (k a).det (k (b-c))≠0 := by rw [hit]; exact d.separated hb hc
  have e : a-b=c := by rw [hit]; abel
  have sep' : (k (a+b)).det (k c)≠0 := by
    have h := d.separated ha hb
    rw [e] at h
    exact h
  have left := d.gap b c hb hc
  have right := d.gap a b ha hb
  rw [←hit] at left
  rw [e] at right
  rw [Cube,Canonical.regular sep,Canonical.regular sep',←hit,e,d.same _ ha,d.same _ hc]
  calc
    _ = -Y a*((k a).det (k (b-c))*diff k Y b c^2) := by ring
    _ = -Y c*((k (a+b)).det (k c)*diff k Y a b^2) := by rw [left,right]; ring
    _ = _ := by ring

private theorem flip_last (a b c : H) : Cube k Y a b (-c) → Cube k Y a b c := by
  rw [Cube,Cube,d.neg_last b,d.neg_last (a+b),d.neg_last (a-b),sub_neg_eq_add,
    ←sub_eq_add_neg]
  intro h
  rw [mul_comm (diff k Y a (b+c))]
  exact h

private theorem flip_mid (a b c : H) : Cube k Y a (-b) c → Cube k Y a b c := by
  rw [Cube,Cube,d.sqneg,d.neg_last,
    show -b+c= -(b-c) by abel,show -b-c= -(b+c) by abel,d.neg_last,d.neg_last,
    sub_neg_eq_add,←sub_eq_add_neg]
  intro h
  rw [mul_comm (diff k Y a (b+c)),mul_comm (diff k Y (a+b) c)]
  exact h

private theorem all_affine {a b c : H} (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    Cube k Y a b c := by
  have bn := neg_ne_zero.mpr hb
  have cn := neg_ne_zero.mpr hc
  by_cases p : (k a).det (k (b+c))=0
  · rcases (d.kernel _ _).mp p with e|e
    · exact d.special ha hb hc e
    · apply d.flip_mid
      apply d.flip_last
      exact d.special ha bn cn (by rw [e]; abel)
  by_cases m : (k a).det (k (b-c))=0
  · rcases (d.kernel _ _).mp m with e|e
    · apply d.flip_last
      exact d.special ha hb cn (by rw [e]; abel)
    · apply d.flip_mid
      exact d.special ha bn hc (by rw [e]; abel)
  exact d.ordinary a b c p m

private theorem start_same {b : H} (hb : b≠0) : Cube k Y 0 b b := by
  have h : diff k Y (-b) b= -Y (-b) := by
    rw [←d.neg_last (-b) b,d.same _ (neg_ne_zero.mpr hb)]
  rw [Cube,sub_self,d.first _ (d.two_ne _ hb),d.base,d.first _ hb,zero_add,zero_sub,
      h,d.odd,d.same _ hb]
  ring

private theorem start {b c : H} (hb : b≠0) : Cube k Y 0 b c := by
  by_cases eq : (k b).det (k c)=0
  · rcases (d.kernel _ _).mp eq with e|e
    · subst c
      exact d.start_same hb
    · apply d.flip_last
      rw [←e]
      exact d.start_same hb
  have plus : b+c≠0 := fun e => eq ((d.kernel _ _).mpr (.inr (eq_neg_of_add_eq_zero_left e)))
  have minus : b-c≠0 := fun e => eq ((d.kernel _ _).mpr (.inl (sub_eq_zero.mp e)))
  have n : (k (-b)).det (k c)≠0 := by rw [d.even]; exact eq
  rw [Cube,d.first _ plus,d.first _ minus,d.first _ hb,zero_add,zero_sub,
    Canonical.regular eq,Canonical.regular n,d.even]
  ring

theorem cube (a b c : H) :
    diff k Y a (b+c)*diff k Y a (b-c)*diff k Y b c^2 =
      diff k Y (a+b) c*diff k Y (a-b) c*diff k Y a b^2 := by
  by_cases z : c=0
  · subst c
    rw [add_zero,sub_zero,d.base,d.base,d.base]
    ring
  by_cases e : b=0
  · subst b
    rw [zero_add,zero_sub,add_zero,sub_zero,d.neg_last,d.first _ z,d.base]
    ring
  by_cases h : a=0
  · subst a
    exact d.start e
  exact d.all_affine h e z

end ECDLP.Tate.Secants
