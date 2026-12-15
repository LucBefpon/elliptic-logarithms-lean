import Review.formal.TateFinite

/-!
# A triangular summation domain as two ordinary boxes
All reindexing identities hold exactly over an arbitrary commutative ring.
Terms above the diagonal cutoff are assumed to be zero.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R]

theorem total_single (N k : Nat) (f : Nat → R) :
    total N (fun j => if k=j then f j else 0) = if k<N then f k else 0 := by
  induction N with
  | zero => rw [total,ite_eq_right (by omega)]
  | succ N ih =>
    rw [total,ih]
    by_cases a : k=N
    · rw [a,ite_eq_right (by omega),ite_eq_left rfl,ite_eq_left (by omega)]; grobner
    rw [ite_eq_right a,Semiring.add_zero]
    simp only [show k<N ↔ k<N+1 by omega]

theorem total_cut (N k : Nat) (f : Nat → R) (h : k≤N) :
    total N (fun i => if i<k then f i else 0) = total k f := by
  induction N with
  | zero => rw [show k=0 by omega,total,total]
  | succ N ih =>
    by_cases p : k≤N
    · rw [total,ih p,ite_eq_right (by omega),Semiring.add_zero]
    rw [show k=N+1 by omega]
    apply total_congr
    intro i hi
    rw [ite_eq_left hi]

/-- The terms of one fixed parity in a symmetric interval. -/
def diagonal (n : Nat) (f : Int → R) :=
  total (n+1) fun i => f (2*(i:Int) - n)

theorem diagonal_zero (f : Int → R) : diagonal 0 f = f 0 := by
  simp only [diagonal,total,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
  grobner

theorem diagonal_two (n : Nat) (f : Int → R) :
    diagonal (n+2) f =
      diagonal n f + (f (-((n:Int)+2)) + f ((n:Int)+2)) := by
  unfold diagonal
  rw [total_step, total]
  simp only [Int.natCast_succ]
  rw [show 2*(((0:Nat):Int))-((n:Int)+1+1) = -((n:Int)+2) by omega,
    show 2*((n:Int)+1+1)-((n:Int)+1+1)=(n:Int)+2 by omega]
  have a : (fun i : Nat => f (2*((i:Int)+1)-((n:Int)+1+1))) =
      (fun i : Nat => f (2*(i:Int)-n)) := by
    funext i
    rw [show 2*((i:Int)+1)-((n:Int)+1+1)=2*(i:Int)-n by omega]
  rw [a]
  grobner

theorem sym_diagonal (n : Nat) (f : Int → R) :
    sym (n+1) f = diagonal (n+1) f + diagonal n f := by
  induction n with
  | zero =>
    rw [sym,sym,diagonal_zero,diagonal,total,total,total]
    simp
    grobner
  | succ n ih =>
    rw [sym,ih,diagonal_two n,Int.natCast_succ,show (n:Int)+1+1=n+2 by omega]
    grobner

theorem total_reindex (H : Nat) (F : Nat → Int → R)
    (hz : ∀ l, H<l → ∀ v, F l v = 0) :
    total (H+1) (fun i => total (H+1) (fun j => F (i+j) ((i:Int)-j))) =
    total (H+1) (fun l => diagonal l (F l)) := by
  let z (i j l : Nat) := if i+j=l then F l ((i:Int)-j) else 0
  have expand (i j : Nat) : F (i+j) ((i:Int)-j) = total (H+1) (z i j) := by
    unfold z
    rw [total_single (H+1) (i+j) (fun l => F l ((i:Int)-j))]
    split
    · rfl
    · exact hz _ (by omega) _
  have inner (l : Nat) (hl : l<H+1) (i : Nat) :
      total (H+1) (fun j => z i j l) =
      if i<l+1 then F l (2*(i:Int)-l) else 0 := by
    by_cases h : i<l+1
    · rw [ite_eq_left h]
      have eq : (fun j => z i j l) =
          (fun j : Nat => if l-i=j then F l ((i:Int)-j) else 0) := by
        funext j
        unfold z
        simp only [show i+j=l ↔ l-i=j by omega]
      rw [eq,total_single (H+1) (l-i) (fun j => F l ((i:Int)-j)),
        ite_eq_left (by omega),show (i:Int)-((l-i:Nat):Int)=2*(i:Int)-l by omega]
    rw [ite_eq_right h,←total_zero (R:=R) (H+1)]
    apply total_congr
    intro j _
    unfold z
    rw [ite_eq_right (by omega)]
  calc
    _ = total (H+1) (fun i => total (H+1) (fun l => total (H+1) (fun j => z i j l))) := by
      apply total_congr
      intro i _
      rw [←total_total (H+1) (H+1) (z i)]
      exact total_congr (fun j _ => expand i j)
    _ = total (H+1) (fun l => total (H+1) (fun i => total (H+1) (fun j => z i j l))) :=
      total_total (H+1) (H+1) (fun i l => total (H+1) (fun j => z i j l))
    _ = _ := by
      apply total_congr
      intro l hl
      rw [diagonal,←total_cut (H+1) (l+1) (fun i => F l (2*(i:Int)-l)) (by omega)]
      exact total_congr (fun i _ => inner l hl i)

/-- The offsets 0 and 1 distinguish the two parities of l+v. -/
def rectangle (H : Nat) (F : Nat → Int → R) (e : Nat) :=
  total (H+1) fun i => total (H+1) fun j => F (i+j+e) ((i:Int)-j)

theorem two_boxes (H : Nat) (F : Nat → Int → R)
    (hz : ∀ l, H<l → ∀ v, F l v = 0) :
    total (H+1) (fun l => sym l (F l)) = rectangle H F 0 + rectangle H F 1 := by
  have h0 : rectangle H F 0 = total (H+1) (fun l => diagonal l (F l)) :=
    total_reindex H F hz
  have h1 : rectangle H F 1 = total (H+1) (fun l => diagonal l (F (l+1))) :=
    total_reindex H (fun l => F (l+1)) (fun l h => hz _ (by omega))
  have a : diagonal H (F (H+1)) = 0 := by
    unfold diagonal
    rw [←total_zero (R:=R) (H+1)]
    exact total_congr fun _ _ => hz _ (by omega) _
  rw [h0,h1,total_step, total_step H (fun l => diagonal l (F l)),
    total,a,Semiring.add_zero,
    sym,diagonal_zero]
  simp only [sym_diagonal,total_add]
  grobner

end ECDLP.Tate
