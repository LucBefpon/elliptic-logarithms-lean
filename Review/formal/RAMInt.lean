import Review.formal.RAMTable

/-!
# Signed integer instructions derived from natural arithmetic
Both components of a difference are reduced after each instruction.
The remainder convention is Lean's Euclidean convention, including
the behavior at the zero divisor.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}
variable {x y : ι → ℤ}

namespace BoolE
variable {p q : ι → Bool}

theorem congr (a : BoolE e p) (h : ∀ i, p i = q i) : BoolE e q := funext h ▸ a

theorem lit (e : Env ι) (b : Bool) : BoolE e (fun _ => b) := NatE.lit _ _

theorem not (a : BoolE e p) : BoolE e (fun i => !(p i)) :=
  NatE.congr (NatE.eq a (NatE.lit _ 0)) fun i => by dsimp only; cases p i <;> rfl

theorem and (a : BoolE e p) (b : BoolE e q) : BoolE e (fun i => p i && q i) :=
  NatE.congr (NatE.mul a b) fun i => by dsimp only; cases p i <;> cases q i <;> rfl

theorem or (a : BoolE e p) (b : BoolE e q) : BoolE e (fun i => p i || q i) :=
  NatE.congr (NatE.max a b) fun i => by dsimp only; cases p i <;> cases q i <;> rfl

end BoolE

namespace IntE

theorem congr (a : IntE e x) (h : ∀ i, x i = y i) : IntE e y := funext h ▸ a

theorem lit (e : Env ι) (k : ℤ) : IntE e (fun _ => k) :=
  (NatE.lit e k.toNat).pair (NatE.lit e (-k).toNat)

theorem toNat (a : IntE e x) : NatE e (fun i => (x i).toNat) := a.fst

theorem negNat (a : IntE e x) : NatE e (fun i => (-(x i)).toNat) := a.snd

theorem diff (a : NatE e u) (b : NatE e v) : IntE e (fun i => (u i:ℤ)-(v i:ℤ)) := by
  apply Build.pair
  · exact NatE.congr (a.sub b) fun i => by dsimp only;omega
  · exact NatE.congr (b.sub a) fun i => by dsimp only;omega

theorem natCast (a : NatE e u) : IntE e (fun i => (u i:ℤ)) :=
  (diff a (NatE.lit e 0)).congr fun i => by omega

theorem natAbs (a : IntE e x) : NatE e (fun i => (x i).natAbs) :=
  NatE.congr (a.toNat.add a.negNat) fun i => by omega

theorem neg (a : IntE e x) : IntE e (fun i => -x i) :=
  (diff a.negNat a.toNat).congr fun i => by omega

theorem add (a : IntE e x) (b : IntE e y) : IntE e (fun i => x i+y i) :=
  (diff (a.toNat.add b.toNat) (a.negNat.add b.negNat)).congr fun i => by omega

theorem sub (a : IntE e x) (b : IntE e y) : IntE e (fun i => x i-y i) :=
  (a.add b.neg).congr fun i => by omega

theorem mul (a : IntE e x) (b : IntE e y) : IntE e (fun i => x i*y i) := by
  apply (diff ((a.toNat.mul b.toNat).add (a.negNat.mul b.negNat))
    ((a.toNat.mul b.negNat).add (a.negNat.mul b.toNat))).congr
  intro i
  have hx : (x i).toNat - ((-x i).toNat:ℤ) = x i := by omega
  have hy : (y i).toNat - ((-y i).toNat:ℤ) = y i := by omega
  push_cast
  calc
    _ = ((x i).toNat-((-x i).toNat:ℤ))*((y i).toNat-((-y i).toNat:ℤ)) := by ring
    _ = _ := by rw [hx,hy]

theorem le (a : IntE e x) (b : IntE e y) : BoolE e (fun i => decide (x i≤y i)) :=
  BoolE.congr ((a.sub b).toNat.eq (NatE.lit e 0)) fun i => by
    simp only [decide_eq_decide];omega

theorem lt (a : IntE e x) (b : IntE e y) : BoolE e (fun i => decide (x i<y i)) :=
  BoolE.congr ((NatE.lit e 0).lt (b.sub a).toNat) fun i => by
    simp only [decide_eq_decide];omega

theorem eq (a : IntE e x) (b : IntE e y) : BoolE e (fun i => decide (x i=y i)) :=
  BoolE.congr ((a.sub b).natAbs.eq (NatE.lit e 0)) fun i => by
    simp only [decide_eq_decide];omega

theorem ite (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (yes : IntE e x) (no : IntE e y) : IntE e (fun i => if p i then x i else y i) :=
  (Build.ite p h yes no).congr fun i => by by_cases z : p i <;> simp [z]

theorem sign (a : IntE e x) : IntE e (fun i => (x i).sign) := by
  let z := lit e 0
  apply (ite _ (a.lt z) (lit e (-1)) (ite _ (z.lt a) (lit e 1) z)).congr
  intro i
  rcases lt_trichotomy (x i) 0 with n|n|n
  · rw [ite_eq_left n,Int.sign_eq_neg_one_of_neg n]
  · simp [n]
  · rw [ite_eq_right (not_lt.mpr n.le),ite_eq_left n,Int.sign_eq_one_of_pos n]

theorem divNat (a : IntE e x) (b : NatE e u) :
    IntE e (fun i => x i/(u i:ℤ)) := by
  have q := natCast (a.natAbs.div b)
  have zero := (a.natAbs.mod b).eq (NatE.lit e 0)
  have adj := ite _ zero (lit e 0) (natCast b).sign
  apply (ite _ (a.lt (lit e 0)) (q.neg.sub adj) q).congr
  intro i
  rw [Int.natCast_ediv]
  by_cases h : x i < 0
  · rw [ite_eq_left h]
    have e1 : ((x i).natAbs:ℤ) = -x i := by omega
    have e2 : (x i).natAbs % u i = 0 ↔ (u i:ℤ) ∣ ((x i).natAbs:ℤ) := by
      rw [←Nat.dvd_iff_mod_eq_zero,Int.natCast_dvd_natCast]
    simp only [e2]
    rw [←Int.neg_ediv,e1,neg_neg]
  · rw [ite_eq_right h,show ((x i).natAbs:ℤ) = x i by omega]

theorem div (a : IntE e x) (b : IntE e y) : IntE e (fun i => x i / y i) := by
  have q := a.divNat b.natAbs
  apply (ite _ (b.lt (lit e 0)) q.neg q).congr
  intro i
  by_cases h : y i < 0
  · rw [ite_eq_left h,show ((y i).natAbs:ℤ) = -y i by omega,Int.ediv_neg,neg_neg]
  · rw [ite_eq_right h,show ((y i).natAbs:ℤ) = y i by omega]

theorem mod (a : IntE e x) (b : IntE e y) : IntE e (fun i => x i % y i) :=
  (a.sub (b.mul (a.div b))).congr fun _ => (Int.emod_def _ _).symm

theorem max (a : IntE e x) (b : IntE e y) : IntE e (fun i => Max.max (x i) (y i)) :=
  (ite _ (a.le b) b a).congr fun i => by split <;> omega

theorem min (a : IntE e x) (b : IntE e y) : IntE e (fun i => Min.min (x i) (y i)) :=
  (ite _ (a.le b) a b).congr fun i => by split <;> omega

end IntE

end ECDLP.RAM

