import Review.formal.GroupRAMBackward

/-!
Prime-power lifting with a regenerated address for each subproblem.
After a failed proposal, forward addressing substitutes a zero digit.
The corresponding backward step returns none regardless of the
placeholder subproblem, so this also handles nonmembers.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction Parameters WeierstrassCurve

namespace Digits
variable {G : Type} [AddCommGroup G]

def proposal (l n k : ℕ) (digit : G → G → Option ℕ) (x : G × G) :=
  digit (l^(n-(k+1)) • x.1) (l^(n-(k+1)) • x.2)

def step (l n k : ℕ) (digit : G → G → Option ℕ) (x : G × G) :=
  let d := (proposal l n k digit x).getD 0
  (l • x.1,x.2 - d • x.1)

def walk (l n : ℕ) (digit : G → G → Option ℕ) (P Q : G) : ℕ → G × G
  | 0 => (P,Q)
  | k+1 => step l n k digit (walk l n digit P Q k)

def result (l n : ℕ) (digit : G → G → Option ℕ) (P Q : G) (k : ℕ) :=
  let x := walk l n digit P Q k
  liftDigits l digit (n-k) x.1 x.2

def insertDigit (l : ℕ) (a b : Option ℕ) :=
  if a=none then none else b.map (fun v => a.getD 0+l*v)

theorem insert_formula (l : ℕ) (d : Option ℕ) (g : ℕ → Option ℕ) :
    insertDigit l d (g (d.getD 0)) = match d with
      | none => none
      | some k => (g k).map (fun j => k+l*j) := by
  cases d <;> rfl

theorem descend (l n : ℕ) (digit : G → G → Option ℕ) (P Q : G)
    {k : ℕ} (lt : k<n) :
    insertDigit l (proposal l n k digit (walk l n digit P Q k)) (result l n digit P Q (k+1)) =
      result l n digit P Q k := by
  dsimp only [result,insertDigit]
  rw [walk,show n-k=n-(k+1)+1 by omega,liftDigits]
  dsimp only [step,proposal]
  let u := walk l n digit P Q k
  exact insert_formula l (proposal l n k digit u)
    (fun d => liftDigits l digit (n-(k+1)) (l • u.1) (u.2-d • u.1))

theorem small {l : ℕ} {digit : G → G → Option ℕ}
    (h : ∀ U V d, digit U V=some d → d<l)
    (n : ℕ) (P Q : G) (k : ℕ) (hit : liftDigits l digit n P Q=some k) : k<l^n := by
  induction n generalizing P Q k with
  | zero => simp [liftDigits] at hit; simp [← hit]
  | succ n ih =>
    rw [liftDigits] at hit
    cases p : digit (l^n • P) (l^n • Q) with
    | none => simp [p] at hit
    | some d =>
      simp only [p,Option.map_eq_some_iff] at hit
      obtain ⟨v,q,rfl⟩ := hit
      exact digit_pack_bound (h _ _ _ p) (ih _ _ _ q)

end Digits

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
    {l n k : ι → ℕ} {F : ι → Extension} {W : ∀ i, Affine (F i).K}
    {P Q : ∀ i, (W i).Point} {digit : ∀ i, (W i).Point → (W i).Point → Option ℕ}

structure DigitE (e : Env ι) {F : ι → Extension} {W : ∀ i, Affine (F i).K}
    (l : ι → ℕ) (digit : ∀ i, (W i).Point → (W i).Point → Option ℕ) : Prop where
  small : ∀ i U V k, digit i U V=some k → k<l i
  read : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
    ∀ {P Q : ∀ j, (W (r j)).Point},
    PointE d (F:=fun j => F (r j)) (W:=fun j => W (r j)) P →
    PointE d (F:=fun j => F (r j)) (W:=fun j => W (r j)) Q →
    OptionE d (fun j => digit (r j) (P j) (Q j))

theorem DigitE.lift (h : DigitE e (F:=F) (W:=W) l digit) (w : Over e d r) :
    DigitE d (F:=fun j => F (r j)) (W:=fun j => W (r j)) (fun j => l (r j))
      (fun j => digit (r j)) where
  small _ := h.small _
  read g := h.read (w.trans g)

theorem OptionE.insertDigit {a b : ι → Option ℕ} (v : NatE e l)
    (x : OptionE e a) (y : OptionE e b) :
    OptionE e (fun i => Digits.insertDigit (l i) (a i) (b i)) :=
  OptionE.ite (fun i => a i=none) x.isNone (OptionE.absent e)
    (y.mapE (f:=fun i z => (a i).getD 0+l i*z) (x.get.add (v.mul y.get)))

namespace BankE
variable (B : BankE e F) (w : CurveE e (F:=F) W)
include B w

theorem scanDigit (a : NatE e l) (s : Subexp e.s l) :
    DigitE e (F:=F) (W:=W) l (fun i U V => GroupReduction.scan U V (l i)) where
  small i := (Work.scanFits (b:=bits (l i)) (l:=l i) (T:=l i)
    ((Nat.le_succ _).trans (Parameters.floor _)) le_rfl).small
  read g _ _ p q := (B.lift g).scan (w.over g) p q (a.lift g) (g.subexp s)

theorem proposal (c : DigitE e (F:=F) (W:=W) l digit) (a : NatE e l)
    (b : NatE e n) (s : Poly e.s n) (j : NatE e k)
    (p : PointE e (F:=F) (W:=W) P) (q : PointE e (F:=F) (W:=W) Q) :
    OptionE e (fun i => Digits.proposal (l i) (n i) (k i) (digit i) (P i,Q i)) := by
  have z := a.pow (b.sub (j.add (NatE.lit e 1))) (s.down fun _ => Nat.sub_le ..)
  exact c.read (Over.refl e) (B.pointMul w z p) (B.pointMul w z q)

def twoPoints {F : Extension} {W : Affine F.K} (x : W.Point × W.Point) :=
  Data.pair (Extension.point x.1) (Extension.point x.2)

theorem digitWalk (c : DigitE e (F:=F) (W:=W) l digit) (a : NatE e l)
    (b : NatE e n) (s : Poly e.s n) (j : NatE e k) (t : Subexp e.s k)
    (p : PointE e (F:=F) (W:=W) P) (q : PointE e (F:=F) (W:=W) Q) :
    Build e (fun i => twoPoints (Digits.walk (l i) (n i) (digit i) (P i) (Q i) (k i))) := by
  let u := fun i => Digits.walk (l i) (n i) (digit i) (P i) (Q i)
  refine Build.steps j t (fun i k => twoPoints (u i k)) (p.pair q) ?_ ?_
  · intro κ d r g x _
    let V := fun j => W (r j)
    exact polyPair ((B.lift g).pointRoom (W:=V) (fun j => (u (r j) (x j)).1))
      ((B.lift g).pointRoom (W:=V) (fun j => (u (r j) (x j)).2))
  · intro κ d r g x hx _ old
    have first : PointE d (F:=fun j => F (r j)) (W:=fun j => W (r j))
        (fun j => (u (r j) (x j)).1) := old.fst
    have last : PointE d (F:=fun j => F (r j)) (W:=fun j => W (r j))
        (fun j => (u (r j) (x j)).2) := old.snd
    have v := (B.lift g).proposal (w.over g) (c.lift g) (a.lift g) (b.lift g)
      (g.poly s) hx first last
    exact ((B.lift g).pointMul (w.over g) (a.lift g) first).pair
      ((B.lift g).pointSub (w.over g) last ((B.lift g).pointMul (w.over g) v.get first))

end BankE
end ECDLP.RAM

