import Review.formal.GroupRAMDigit

/-! Full prime-power component for every priced digit decoder. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction Parameters WeierstrassCurve

variable {ι : Type} {e : Env ι} {l n : ι → ℕ} {F : ι → Extension}
    {W : ∀ i, Affine (F i).K} {P Q : ∀ i, (W i).Point}
    {digit : ∀ i, (W i).Point → (W i).Point → Option ℕ}

namespace BankE
variable (B : BankE e F) (w : CurveE e (F:=F) W)
include B w

theorem liftDigits (c : DigitE e (F:=F) (W:=W) l digit) (a : NatE e l)
    (b : NatE e n) (s : Poly e.s n)
    (p : PointE e (F:=F) (W:=W) P) (q : PointE e (F:=F) (W:=W) Q) :
    OptionE e (fun i => GroupReduction.liftDigits (l i) (digit i) (n i) (P i) (Q i)) := by
  let u := fun i => Digits.result (l i) (n i) (digit i) (P i) (Q i)
  let y := fun i k => Data.n (optionNat (u i k))
  have terminal : OptionE e (fun i => u i (n i)) :=
    (OptionE.present (NatE.lit e 0)).change fun i => by
      simp only [u,Digits.result,Nat.sub_self,GroupReduction.liftDigits]
  have cap := (a.add (NatE.lit e 1)).pow b s
  refine Build.reverseSteps b s.time y terminal ?_ ?_
  · intro κ d r g k _
    refine (g.poly cap.size).down ?_
    intro j
    apply Nat.succ_le_succ
    apply bits_monotone
    cases eq : u (r j) (k j) with
    | none => exact Nat.zero_le _
    | some z =>
      have low := Digits.small (c.small (r j)) _ _ _ z eq
      exact (show z+1 ≤ _ from low).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le ..)))
  · intro κ d r g k hk lt old
    have sub : OptionE d (fun j => u (r j) (k j+1)) := old
    have z := (B.lift g).digitWalk (w.over g) (c.lift g) (a.lift g) (b.lift g)
      (g.poly s) hk ((g.poly s).time.down fun j => (lt j).le) (p.over g) (q.over g)
    let state := fun j => Digits.walk (l (r j)) (n (r j)) (digit (r j)) (P (r j)) (Q (r j)) (k j)
    have first : PointE d (F:=fun j => F (r j)) (W:=fun j => W (r j))
        (fun j => (state j).1) := z.fst
    have last : PointE d (F:=fun j => F (r j)) (W:=fun j => W (r j))
        (fun j => (state j).2) := z.snd
    have item := (B.lift g).proposal (w.over g) (c.lift g) (a.lift g) (b.lift g)
      (g.poly s) hk first last
    exact (OptionE.insertDigit (a.lift g) item sub).change (y:=fun j => u (r j) (k j))
      fun j => Digits.descend _ _ _ _ _ (lt j)

theorem component (c : DigitE e (F:=F) (W:=W) l digit) (a : NatE e l)
    (b : NatE e n) (s : Poly e.s n)
    (p : PointE e (F:=F) (W:=W) P) (q : PointE e (F:=F) (W:=W) Q) :
    AnswerE e (fun i => primePower (l i) (n i) (digit i) (P i) (Q i)) := by
  have j := B.orderExponent w p a b s
  have short := s.down (g:=fun i => GroupReduction.orderExponent (l i) (n i) (P i))
    (fun _ => orderExponent_le ..)
  have ord := a.pow j short
  exact AnswerE.make ord (OptionE.ite _ (B.pointMul w ord q).isZero
    (B.liftDigits w c a j short p q) (OptionE.absent _))

end BankE
end ECDLP.RAM

