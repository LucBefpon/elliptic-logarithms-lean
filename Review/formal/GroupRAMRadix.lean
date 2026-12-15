import Review.formal.GroupRAMMask
import Review.formal.RAMSum

/-! Fixed searches for an admissible radix. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.Signed Parameters Finset

variable {ι : Type} {e : Env ι} {m n D b l : ι → ℕ} {x y : ι → Finset ℕ}

theorem NatE.bit (h : NatE e n) (a : NatE e m) (p : Poly e.s m) :
    BoolE e (fun i => (n i).testBit (m i)) :=
  (((h.div ((NatE.lit e 2).pow a p)).mod (NatE.lit e 2)).eq (NatE.lit e 1)).congr
    fun _ => Nat.testBit_eq_decide_div_mod_eq.symm

theorem MaskE.unsigned (a : MaskE e m x) (h : NatE e m) (s : SmallDim e.s m)
    (u : NatE e D) : NatE e (fun i => Signed.unsigned (D i) (x i)) := by
  obtain ⟨z,c,p,t⟩ := a
  let f := fun i k => if (z i).testBit (m i-1-k) then D i^k else 0
  refine (NatE.sum h s.poly.time (fun i j => f i j.val) ?_).congr ?_
  · let w := tab_over h
    have pos := tab_index h
    have exp := NatE.sub (NatE.sub (h.lift w) (NatE.lit _ 1)) pos
    have bound := (w.poly s.poly).down
      (g:=fun j => m j.1-1-col j) fun _ => (Nat.sub_le ..).trans (Nat.sub_le ..)
    have test := NatE.bit (c.lift w) exp bound
    have value := NatE.pow (u.lift w) pos ((w.poly s.poly).down fun j => (col_lt j).le)
    exact NatE.cond test value (NatE.lit _ 0)
  · intro i
    rw [← Finset.sum_range (f i),Signed.unsigned,t i,Search.mask,sum_filter]

theorem MaskE.weight (a : MaskE e m x) (b : MaskE e m y)
    (h : NatE e m) (s : SmallDim e.s m) (u : NatE e D) (v : NatE e n) :
    NatE e (fun i => Signed.weight (n i) (D i) (x i,y i)) :=
  (a.unsigned h s u).add (v.sub ((b.unsigned h s u).mod v))

theorem testRadixE (h : NatE e m) (s : SmallDim e.s m) (u : NatE e D) (v : NatE e n) :
    BoolE e (fun i => testRadix (m i) (n i) (D i)) := by
  let f := fun i z => if (weight (n i) (D i) z).Coprime (n i) then none else some 0
  have code : OptionE e (fun i => firstPattern (m i) (f i)) := by
    apply OptionE.firstPattern h s
    intro κ d r w x y a b
    have p := a.weight b (h.lift w) (w.smallDim s) (u.lift w) (v.lift w)
    exact OptionE.ite _ (p.coprime (v.lift w)) (OptionE.absent _) (OptionE.present (NatE.lit _ 0))
  refine code.isNone.congr ?_
  intro i
  rw [Bool.eq_iff_iff,decide_eq_true_eq,testRadix,Option.isNone_iff_eq_none,
    firstPattern_none,firstPattern_none]
  simp [f]

theorem NatE.candidate (u : NatE e D) (v : NatE e n) :
    NatE e (fun i => GroupReduction.candidate (D i) (n i)) :=
  u.add ((NatE.lit _ 2).mul v)

theorem pickIndexE (h : NatE e m) (s : SmallDim e.s m) (u : NatE e D)
    (v : NatE e n) (len : NatE e l) (t : Subexp e.s l) :
    OptionE e (fun i => pickIndex (m i) (n i) (D i) (l i)) := by
  let f := fun i j => if testRadix (m i) (n i) (candidate (D i) j) then some j else none
  refine (OptionE.scan true len t f ?_).change ?_
  · intro κ d r w j hj _
    have ok := testRadixE (h.lift w) (w.smallDim s) (NatE.candidate (u.lift w) hj) (v.lift w)
    exact OptionE.cond ok (OptionE.present hj) (OptionE.absent _)
  · intro i
    induction l i with
    | zero => rfl
    | succ k ih =>
      rw [Search.scan,ih,pickIndex]
      unfold f
      cases testRadix (m i) (n i) (candidate (D i) k) <;> rfl

theorem trialsE (a : NatE e b) (h : NatE e m) (s : SmallDim e.s m) :
    NatE e (fun i => trials (b i) (m i)) :=
  (a.mul (((NatE.lit e 2).pow ((NatE.lit e 2).mul h) (s.scale 2).poly).mul h)).add
    (NatE.lit _ 1)

theorem trialsTime (a : Poly e.s b) (s : SmallDim e.s m) :
    Subexp e.s (fun i => trials (b i) (m i)) :=
  (a.time.mul ((Poly.raise (Bound.lit _ 2) (s.scale 2)).mul s.poly.time)).add (Bound.lit _ 1)

theorem cutoffE (a : NatE e b) : NatE e (fun i => cutoff (b i)) :=
  (NatE.lit e 100).mul ((a.add (NatE.lit _ 2)).pow (NatE.lit _ 2) (Bound.lit _ 2))

theorem thresholdE (a : NatE e b) (h : NatE e m) (s : SmallDim e.s m) :
    NatE e (fun i => threshold (b i) (m i)) :=
  ((NatE.lit e 2).mul (trialsE a h s)).add (cutoffE a)

theorem thresholdTime (a : Poly e.s b) (s : SmallDim e.s m) :
    Subexp e.s (fun i => threshold (b i) (m i)) :=
  ((Bound.lit _ 2).mul (trialsTime a s)).add
    ((Bound.lit _ 100).mul ((a.time.add (Bound.lit _ 2)).pow 2))

theorem chooseE (a : NatE e b) (p : Poly e.s b) (h : NatE e m) (s : SmallDim e.s m)
    (u : NatE e D) (v : NatE e n) :
    OptionE e (fun i => Signed.choose (b i) (m i) (D i) (n i)) := by
  have z := pickIndexE h s u v (trialsE a h s) (trialsTime p s)
  exact z.mapE (f:=fun i => candidate (D i)) (u.candidate z.get)

end ECDLP.RAM

