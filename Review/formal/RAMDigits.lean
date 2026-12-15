import Review.formal.RAMTreeSize

/-!
# Odd radix digits

Processing positions from the most significant to the least permits
prepending the two rows of an even positive digit without a reversal.
-/
namespace ECDLP.RAM.MarkerProgram
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
open ECDLP.Tate.Uniform
open MathProofs.EllipticThreshold.ThetaMarker
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {r : β → Data} {l m : ι → List α}
variable {d n D j : ι → ℕ}

open ECDLP.Marker
variable {T : ι → Tree} {a : ι → List Factor}
variable {base : ι → Factor} {u : ι → List (List Factor)}

theorem LeafE.lift (v : LeafE e a) (w : Over e f ρ) :
    LeafE f (fun i => a (ρ i)) := Build.lift (r:=ρ) v w

theorem LeafE.nil (e : Env ι) : LeafE e (fun _ => []) :=
  (NatE.lit _ 1).pair (NatE.lit _ 0)

theorem LeafE.cons (h : LeafE e a) (b : NatE e (fun i => (base i).m)) :
    LeafE e (fun i => base i :: a i) :=
  (b.mul h.wt).pair (((NatE.lit _ 0).pair (h.wt.pair b)).pair h.gates)

theorem LeafE.replicate (b : NatE e (fun i => (base i).m)) (pos : ∀ i, 0 < (base i).m)
    (h : NatE e j) (p : Poly e.s j) :
    LeafE e (fun i => List.replicate (j i) (base i)) := by
  let z := fun i k => leaf (List.replicate k (base i))
  have r : ShortStates e j z := by
    refine (poly_pull (leafPoly p (b.pow h p).width b.width) row).down ?_
    intro v
    change (leaf (List.replicate (col v) (base (row v)))).size ≤ _
    refine leafSize ?_ ?_ ?_
    · rw [weight_replicate]
      exact Nat.pow_le_pow_right (pos _) (col_lt v).le
    · intro a ha
      have e := (List.mem_replicate.mp ha).2
      rw [e]
    · rw [List.length_replicate]
      exact (col_lt v).le
  have step : Build (visit h r) (fun v => z (row v) (col v+1)) := by
    have u : LeafE (visit h r) (fun v => List.replicate (col v) (base (row v))) := visit_state h r
    exact (u.cons (base:=fun v => base (row v)) (b.lift (visit_over h r))).congr
      fun _ => by simp only [z,List.replicate_succ]
  exact Build.fold h p.time z (LeafE.nil e) r step

def addDigit (base : Factor) (j m : ℕ) (l : List (List Factor)) :=
  (splitDigit m).map (· ++ List.replicate j base) ++ l

theorem addDigitE (v : LeafE e (fun i => List.replicate (j i) (base i)))
    (g : NatE e n) (s : Chain e leaf u) :
    Chain e leaf (fun i => addDigit (base i) (j i) (n i) (u i)) := by
  let odd i := n i%2=1
  let zero i := n i=0
  have k := v.cons (base:=fun _ => one) (NatE.lit _ 1)
  have q := (g.mod (NatE.lit e 2)).eq (NatE.lit e 1)
  apply Build.branch zero (g.eq (NatE.lit e 0))
  · exact (s.pull _).congr fun i => by
      simp [addDigit,splitDigit,show n i.val=0 from i.property]
  have w := Over.restrict e (fun i => ¬zero i)
  apply Build.branch (fun i : {i // ¬zero i} => odd i.val) (q.pull Subtype.val)
  · let r := w.trans (Over.restrict _ (fun i => odd i.val))
    let c := fun i : {i : {i // ¬zero i} // odd i.val} => factor (n i.val.val) i.property
    have y := v.lift r
    have t := y.cons (base:=c) (g.lift r)
    apply (t.pair (s.lift r)).congr
    intro i
    simp only [addDigit,splitDigit,dite_eq_right (show n i.val.val≠0 from i.val.property),
      dite_eq_left (show n i.val.val%2=1 from i.property),List.map_cons,List.map_nil,
      List.cons_append,List.nil_append]
    rfl
  · let r := w.trans (Over.restrict _ (fun i => ¬odd i.val))
    let c := fun i : {i : {i // ¬zero i} // ¬odd i.val} =>
      factor (n i.val.val-1) (by
        have h : n i.val.val≠0 := i.val.property
        have h' : n i.val.val%2≠1 := i.property
        omega)
    have y := v.lift r
    have t := y.cons (base:=c) ((g.sub (NatE.lit _ 1)).lift r)
    apply ((k.lift r).pair (t.pair (s.lift r))).congr
    intro i
    simp only [addDigit,splitDigit,dite_eq_right (show n i.val.val≠0 from i.val.property),
      dite_eq_right (show n i.val.val%2≠1 from i.property),List.map_cons,List.map_nil,
      List.cons_append,List.nil_append]
    rfl

end ECDLP.RAM.MarkerProgram

