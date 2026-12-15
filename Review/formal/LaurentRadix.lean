import Review.formal.LaurentFeed

/-!
# Concrete Laurent queries for order and logarithm
These definitions use only data passed to an individual box call.
-/
namespace ECDLP.Clear.Radix
set_option autoImplicit false
open Laurent ECDLP.Parameters ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox

variable {b p n D : ℕ} {lo B : Digits b} {I : Type}

def orderJob (n D : ℕ) (lo B : Digits b) : Job (Axis (dim b)) (dim b) :=
  ⟨lo,B,orderG b,fun j => orderForm (dim b) D j 0,tree b n D⟩

def logJob (n D : ℕ) (lo B : Digits b) : Job (Axes (dim b)) (dim b) :=
  ⟨lo,B,logG b,fun j => logForm (dim b) D j 0,tree b n D⟩

theorem valid (hb : 0 < b) (a : RadixData b p n D) (h : ValidBox D lo B)
    [DecidableEq I] (g : I) (x : ℕ → I → LinearIndex (Fin (dim b)))
    (narrow : ∀ j i, Narrow D (x j i)) {H : ℕ}
    (height : 2^precision b ≤ H ∧ 2^level b ≤ H ∧ 3*dim b ≤ H) :
    Job.Valid (I:=I) (d:=dim b) ⟨lo,B,Tate.Lattice.basis g,x,tree b n D⟩ H n D := by
  have hd : D ≤ H := (show D < 2^level b from a.upper).le.trans height.2.1
  refine ⟨h,?_,?_,?_⟩
  · intro z hz
    have y := (tree_data a).2.2.2 z hz
    exact ⟨(Nat.le_of_succ_le y.1).trans height.2.2,y.2,hd⟩
  · intro i
    change Tiny H 1 (Tate.Lattice.basis g i)
    rw [Tate.Lattice.basis_apply]
    split
    · exact (Tiny.one H).up (by decide)
    · exact Tiny.zero _ _
  · intro v hv j i
    apply Tiny.base
    have sz := (narrow j i).evaluated (inside h hv)
    have hi := (precision_bound hb a).trans height.1
    exact sz.trans (by omega)

theorem orderValid (hb : 0 < b) (a : RadixData b p n D) (h : ValidBox D lo B) :
    (orderJob n D lo B).Valid (single b allowance).H n D :=
  valid hb a h _ _ (fun j => order_narrow ((Nat.two_pow_pos _).trans a.lower) (by decide) j)
    (single b allowance).adequate

theorem logValid (hb : 0 < b) (a : RadixData b p n D) (h : ValidBox D lo B) :
    (logJob n D lo B).Valid (pair b allowance).H n D :=
  valid hb a h _ _ (fun j => log_narrow ((Nat.two_pow_pos _).trans a.lower) (by decide) j)
    (pair b allowance).adequate

variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
    (o : FourierBox.Oracle) (L : BasisLift K b)
noncomputable section

def source (W : WeierstrassCurve.Affine K) : Source b allowance W where
  one n D P lo B :=
    (single b allowance).feed o L (Signed.half n P) (Signed.half n P)
      (orderMap _ D) (orderJob n D lo B)
  two n D P Q lo B :=
    (pair b allowance).feed o L (Signed.half n P) (Signed.half n Q)
      (logMap _ D) (logJob n D lo B)

theorem form (ok : FourierBox.Accurate o) (W : WeierstrassCurve.Affine K) :
    Accurate L (source o L W) p := by
  constructor
  · intro n D hb a P lo B h
    have room : (single b allowance).extra (single b allowance).H =
        allowance (Fintype.card (Axis (dim b))) (single b allowance).H := by
      rw [Fintype.card_fin];rfl
    exact (single b allowance).feeds o L _ _ (orderMap _ D) _ ok room
      (orderValid hb a h) (orderRequest hb a h) rfl rfl (fun _ => rfl)
  · intro n D hb a P Q lo B h
    have room : (pair b allowance).extra (pair b allowance).H =
        allowance (Fintype.card (Axes (dim b))) (pair b allowance).H := by
      rw [Fintype.card_sum,Fintype.card_fin,show 2*dim b + 2*dim b = 4*dim b by omega];rfl
    exact (pair b allowance).feeds o L _ _ (logMap _ D) _ ok room
      (logValid hb a h) (logRequest hb a h) rfl rfl (fun _ => rfl)

def built (p : ℕ) (W : WeierstrassCurve.Affine K) := backend L (source o L W) p

theorem exact [CharP K p] (hb : 0 < b) (ok : FourierBox.Accurate o) :
    ExactBoxes p (built o L p W) := boxes L _ hb (form o L ok W)

end
end ECDLP.Clear.Radix
