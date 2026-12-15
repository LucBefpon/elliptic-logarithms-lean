import Review.formal.TateLaurentVectors

/-!
# Integer schedules for the central and side rectangles
In particular the factor 2m+1 is formed from the half-index by signed
arithmetic. Triangular numbers are evaluated without a sign restriction.
-/
namespace ECDLP.Tate.Schedule.LaurentReader.Probe
set_option autoImplicit false
open Integer Laurent
variable {I : Type} {N m e : Nat} {p : Vec I} {s : Slots}

def part (len : m≤N) : Cost N 1 3 (m/2:Nat) := by
  rw [Int.natCast_ediv]
  exact (Register.nat m len).div two

def twice (a : Cost N 1 3 m) : Cost N 3 7 (2*m+1:Nat) := by
  push_cast
  exact (two.mul a).add one

def scale (a : Cost N 1 3 m) : Cost N 5 20 (4*Cubic.g m:Nat) := by
  have h : ((4*Cubic.g m:Nat):Int)=4*(2*(m:Int)*(m+1)) := by
    unfold Cubic.g
    push_cast
    ring
  rw [h]
  exact (four.mul ((two.mul a).mul (a.add one))).up (by decide) (by decide)

def shiftBy (v : Vector N 5 27 p) (a : Cost N 1 3 m) :
    Vector N 7 80 (shift p (2*(1-((2*m+1:Nat):Int)))) := by
  rintro ((_|_)|i|⟨i,j⟩)
  · exact zero.up (by decide) (by decide)
  · exact zero.up (by decide) (by decide)
  · exact ((v i).mul (two.mul (one.sub (twice a)))).up (by decide) (by decide)
  exact zero.up (by decide) (by decide)

def lastWord {n r u : Int} (v : Vector N 5 27 p)
    (b : Cost N 7 44 n) (c : Cost N 7 44 r) (f : Cost N 7 44 u) :
    Vector N 9 80 (word n r (fun i => p i*(4*u)) 0) := by
  rintro ((_|_)|i|⟨i,j⟩)
  · exact b.up (by decide) (by decide)
  · exact c.up (by decide) (by decide)
  · exact ((v i).mul (four.mul f)).up (by decide) (by decide)
  exact zero.up (by decide) (by decide)

def multiple {n r u : Int} (v : Vector N 5 27 p) (a : Cost N 1 3 m)
    (b : Cost N 7 44 n) (c : Cost N 7 44 r) (f : Cost N 7 44 u) :
    Vector N 10 566 (odd p m n r u) := fun i =>
  (((diagonal v (scale a) i).add (shiftBy v a i)).add (lastWord v b c f i)).up
    le_rfl (by decide)

def centerAt (v : Vector N 5 27 p) (a : Cost N 1 3 m) (b : Cost N 0 1 e)
    (t : Vector N 0 1 s) : Vector N 10 566 (center p m e s) :=
  let l := ((t 0).add (t 1)).add b
  multiple v a ((triangle (negative l)).up (by decide) (by decide))
    (l.up (by decide) (by decide))
    ((((twice a).mul ((t 0).sub (t 1))).add (t 2)).up (by decide) (by decide))

def sideAt (v : Vector N 5 27 p) (a : Cost N 1 3 m) (t : Vector N 0 1 s)
    (neg : Bool) : Vector N 10 566 (side p m neg s) := by
  let r := (t 1).add one
  let h := (twice a).mul (t 0)
  let y := (t 0).add r
  let z := ((triangle (t 0)).add (triangle (negative r))).add (r.mul (t 2))
  unfold side
  refine multiple v a (z.up (by decide) (by decide)) (y.up (by decide) (by decide)) ?_
  split
  · exact ((h.sub (t 2)).sub one).up (by decide) (by decide)
  exact (h.add (t 2)).up (by decide) (by decide)

end ECDLP.Tate.Schedule.LaurentReader.Probe
