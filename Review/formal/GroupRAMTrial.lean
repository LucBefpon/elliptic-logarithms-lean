import Review.formal.GroupRAMRaw

/-!
A binary scalar loop over formal points and the complete Frobenius
trial. The depth bound controls the number of retained generators
even when every attempted inversion fails.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction.Trace WeierstrassCurve

variable {ι : Type} {e : Env ι} {A : RingCode ι} {W : ∀ i, Affine (A.R i)}
  {s : Inverter A} {J : ∀ i, List (A.R i)} {p : ∀ i, Raw (A.R i)}
  {n m : ι → ℕ}

namespace SolverE
variable (P : SolverE e A s)
include P

theorem scale (w : ModelE e A W) (a : RawE e A p) (b : NatE e n) (I : SeqE e A.enc J) :
    RunE e A s A.raw (fun i => Raw.scale (W i) (n i) (p i)) J := by
  let run := fun i k l => (Raw.times (W i) (p i) k l).run (s i) (J i)
  refine Build.binaryChain b (fun i k l => A.runData A.raw i (run i k l))
    (P.ring.origin.pair I) ?_ ?_
  · intro κ d r v k l hk _
    have room : Poly d.s (fun j => (run (r j) (k j) (l j)).2.length) := by
      refine ((v.poly I.count).add ((Bound.lit _ 4).mul (v.poly b.width))).down fun j => ?_
      exact (Program.length_le (Raw.times_depth ..) _ _).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hk j).le) _)
    exact polyPair ((P.ring.lift v).rawSpace (fun j => (run (r j) (k j) (l j)).1))
      (SeqE.room (code:=(A.atMap r).enc) room (fun h => P.ring.sizes (v.trans h)))
  · intro κ d r v k l _ hl _ _ old
    have t : RunE d (A.atMap r) (fun j => s (r j)) (A.atMap r).raw
        (fun j => Raw.times (W (r j)) (p (r j)) (k j) (l j/2)) (fun j => J (r j)) := old
    have u := (P.lift v).plus (w.lift v) t.result t.result t.ideal
    have q := (P.lift v).plus (w.lift v) u.result (a.over v) u.ideal
    let f := fun j (x : Raw (A.R (r j))) =>
      if l j%2=0 then Program.done x else Raw.plus (W (r j)) x (p (r j))
    have y := u.bind f (RunE.ite _ ((hl.mod (NatE.lit _ 2)).eq (NatE.lit _ 0))
      (RunE.done u.result u.ideal) q)
    exact t.bind (fun j x => (Raw.plus (W (r j)) x x).bind (f j)) y

theorem trial (w : ModelE e A W) (a : RawE e A p) (q : NatE e n) (j : NatE e m)
    (I : SeqE e A.enc J) :
    RunE e A s truth (fun i => Raw.test (W i) (n i) (m i) (p i)) J := by
  have r := P.ring.power a q
  have t := P.ring.power r q
  have b := P.scale w a q I
  have c := P.plus w t b.result b.ideal
  have d := P.scale w r j c.ideal
  have g := P.plus w c.result d.result d.ideal
  have v := P.scale w r (q.add (NatE.lit _ 1)) g.ideal
  have h := P.equal g.result v.result v.ideal
  unfold Raw.test
  refine b.bind _ ?_
  refine c.bind _ ?_
  refine d.bind _ ?_
  refine g.bind _ ?_
  exact v.bind _ h

end SolverE
end ECDLP.RAM
