import Review.formal.TateLaurentOdd

/-!
# Compiling one flattened exponent
Coordinates outside the box are evaluated by the same signed formula.
Only the input affine coefficients need bounds, not the values there.
-/
namespace ECDLP.Tate.Schedule.LaurentReader.Probe
set_option autoImplicit false
open Integer Laurent
variable {I : Type} {N H n D d : Nat} {g : Vec I} {x : Nat → Vec I}
    {a : Gates} {s : Slots} {z : Marker.Gate}

def localGate (p : Vector N 3 6 g) (v : ∀ j, Vector N 3 6 (x j))
    (t : Vector N 0 1 s) (hz : z.fits n D) (lim : D≤N) (b : Fin 4) :
    Vector N 10 566 (gate g x z b s) := by
  let r := fun i => (p i).add (p i)
  cases z with
  | step j f =>
    have size : f.m ≤ D := hz.2
    simp only [gate]
    split
    · exact centerAt (vector (v j)) (part (size.trans lim))
        (coord (by omega)) t
    exact sideAt (vector (v j)) (part (size.trans lim)) t _
  | delta i j =>
    exact product (vector p) (v:=x i-x j+(g+g))
      (fun k => ((v i k).sub (v j k)).add (r k)) (vector p) t
  | left i j =>
    exact product (vector p) (v:=x i+(g+g)) (w:=x j-g)
      (fun k => ((v i k).add (r k)).up (by decide) (by decide))
      (fun k => ((v j k).sub (p k)).up (by decide) (by decide)) t
  | right i j =>
    exact product (vector p) (v:=x j-(g+g)) (w:=x i+g)
      (fun k => ((v j k).sub (r k)).up (by decide) (by decide))
      (fun k => ((v i k).add (p k)).up (by decide) (by decide)) t

variable (u : Job I d) (h : u.Valid H n D) (lim : H≤N) (dim : d≤N)
    (narrow : ∀ j i, (u.x j i).Bounded (D+3)) (ha : a ∈ Marker.code u.tree)
    (b : Choice a) (y : Vec (Ax (Fin d) a))

def expr (hy : ∀ i, (y i).natAbs ≤ 2) :
    Vector N 11 567 (u.expr a b y) := by
  let small := h.small a ha
  have lm := small.base.trans lim
  let p : Vector N 3 6 u.g := fun i => by
    have e := h.hg i
    rw [Tiny,pow_one] at e
    exact (coord (by omega)).up (by decide) (by decide)
  let v : ∀ j, Vector N 3 6 (indices u.x (rest y) j) := fun j i => by
    refine linear (f:=u.x j i) (y:=rest y) (fun k => coord ?_) dim ?_
    · have := hy (.inl k)
      unfold rest
      omega
    have w := narrow j i
    exact ⟨w.1.trans (by omega),fun k => (w.2 k).trans (by omega)⟩
  have len : Fintype.card (Row a)≤N := by
    rw [Fintype.card_fin]
    exact small.len.trans lim
  let t : ∀ i, Vector N 0 1 (slots y i) := fun i j =>
    coord ((hy (.inr (i,j))).trans (by omega))
  intro k
  rw [Job.expr,entry,Finset.sum_apply]
  exact Register.table (rows a) len fun i =>
    localGate p v (t i) (small.bound _ (a.get_mem i)) lm (b i) k

end ECDLP.Tate.Schedule.LaurentReader.Probe
