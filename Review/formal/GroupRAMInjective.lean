import Review.formal.GroupRAMHeader

/-! The public description determines the represented field, model and points. -/
namespace ECDLP.RAM
set_option autoImplicit false
open GroupReduction.Trace WeierstrassCurve

theorem packed_injective : Function.Injective pack := by
  intro x y h
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons => contradiction
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      obtain ⟨rfl,z⟩ : a=b ∧ pack x=pack y := Data.pair.inj h
      exact congrArg (List.cons a) (ih z)

theorem table_injective {n : ℕ} : Function.Injective (@table n) :=
  fun _ _ h => List.ofFn_injective (packed_injective h)

namespace Extension
variable {F : Extension}

theorem relation_injective {p n : ℕ} [Fact p.Prime] {c d : Vector (ZMod p) (n+1)}
    (h : table (fun i : Fin (n+1) => .n c[i.val].val) =
      table (fun i : Fin (n+1) => .n d[i.val].val)) : c=d :=
  Vector.ext fun i u => ZMod.val_injective p (Data.n.inj (congrFun (table_injective h) ⟨i,u⟩))

theorem description_injective : Function.Injective description := by
  rintro ⟨p,n,c,hp,hc⟩ ⟨q,m,d,hq,hd⟩ h
  obtain ⟨a,z⟩ := Data.pair.inj h
  have h₁ : p=q := Data.n.inj a
  have h₂ : n=m := Nat.succ.inj (Data.n.inj (Data.pair.inj z).1)
  subst q m
  let : Fact p.Prime := ⟨hp⟩
  have := relation_injective (c:=c) (d:=d) (Data.pair.inj z).2
  subst d
  rfl

theorem value_injective : Function.Injective (value (F:=F)) :=
  fun _ _ h => Block.ext fun j => ZMod.val_injective F.p
    (Data.n.inj (congrFun (table_injective h) j))

theorem curve_injective : Function.Injective (curve (F:=F)) := by
  intro W V h
  simp only [curve,Data.pair.injEq] at h
  exact WeierstrassCurve.ext (value_injective h.1) (value_injective h.2.1)
    (value_injective h.2.2.1) (value_injective h.2.2.2.1) (value_injective h.2.2.2.2)

theorem point_injective {W : Affine F.K} : Function.Injective (point (F:=F) (W:=W)) := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,g⟩) e
  · rfl
  · exact (by exact Nat.zero_ne_one (Data.n.inj (Data.pair.inj e).1) : False).elim
  · exact (by exact Nat.one_ne_zero (Data.n.inj (Data.pair.inj e).1) : False).elim
  · obtain ⟨a,b⟩ := Data.pair.inj (Data.pair.inj e).2
    have hx : x=u := value_injective a
    have hy : y=v := value_injective b
    subst u v
    rfl

end Extension

namespace Problem

theorem input_injective : Function.Injective input := by
  rintro ⟨F,W,w,P,Q⟩ ⟨G,V,v,U,T⟩ e
  obtain ⟨a,b⟩ := Data.pair.inj e
  have h : F=G := Extension.description_injective a
  subst G
  obtain ⟨c,d⟩ := Data.pair.inj b
  have h : W=V := Extension.curve_injective c
  subst V
  obtain ⟨f,g⟩ := Data.pair.inj d
  have h : P=U := Extension.point_injective f
  have k : Q=T := Extension.point_injective g
  subst U T
  rfl

theorem header_injective : Function.Injective header :=
  fun _ _ e => input_injective (Data.pair.inj e).2

open BitStacks

theorem compact_injective : Function.Injective (fun i : Problem => binaryWord i.input) :=
  binary_injective.comp input_injective

theorem padded_injective : Function.Injective (fun i : Problem => binaryWord i.header) :=
  binary_injective.comp header_injective

end Problem
end ECDLP.RAM
