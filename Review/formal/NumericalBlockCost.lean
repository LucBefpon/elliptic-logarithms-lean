import Review.formal.NumericalPointCode
import Review.formal.NumericalWeightCode
import Review.formal.NumericalRootCode

/-!
# The inner Cartesian stream
Compute the principal radical and boundary coefficient once each.
Their scalar register schedules then release all working memory before
the invocation of the cube stream.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Matrix Finset
open scoped Matrix
variable {d : ℕ} {p : Phi d} {w₀ x : Vec d} {P : QPacket (Fin d)}
open Scalar ECDLP.Poisson
variable {s j b₀ e : ℕ} {f : Fin d → Atom} {R : Radical}

structure Fee where
  time : ℕ
  space : ℕ
  word : ℕ
  output : ℕ

def Bills (r : Run ℚ) (y : ℚ) (q : Fee) := Quoted r y q.time q.space q.word q.output

def Fee.stream (q : Fee) (d m n : ℕ) : Fee where
  time := streamTime d m n q.time
  space := streamSpace d q.space
  word := streamWord d m n q.output q.word
  output := streamSize d m n q.output

def Fee.before (q : Fee) (t s a retained : ℕ) : Fee where
  time := t+q.time
  space := max s (retained+q.space)
  word := max a q.word
  output := q.output

def Fee.control (q : Fee) (t s a : ℕ) : Fee where
  time := t+q.time
  space := s+q.space
  word := max a q.word
  output := q.output

theorem Bills.before {α : Type} {x : α} {g : α → Run ℚ} {p : Run α} {q : Fee}
    (l : Paid p x t s a) (h : Bills (g x) u q) (r : ℕ) :
    Bills (p.follow g r) u (q.before t s a r) :=
  ⟨l.follow (f:=g) h.paid r,h.size⟩

theorem Bills.control {p : Run ℚ} {q : Fee} (h : Bills p u q) (t s a : ℕ) :
    Bills (p.frame t s a) u (q.control t s a) := ⟨h.paid.frame t s a,h.size⟩

theorem Bills.stream {α : Type} {v : Fin d → Finset α}
    {r : (Fin d → α) → Run ℚ} {g : (Fin d → α) → ℚ} {q : Fee}
    (l : ∀ i, (v i).card ≤ m)
    (p : ∀ y ∈ Fintype.piFinset v, Bills (r y) (g y) q) (n : ℕ) :
    Bills (streamed v n r) (Stream.out v n g) (q.stream d m n) :=
  streamed_paid l p n

def pointFee (d s a b k t : ℕ) : Fee :=
  ⟨termTime d t,5*termTime d t,2*termWord d s a b k t+1,termBits d s a b k t⟩

def cubeRun (P : QPacket (Fin d)) (s k t : ℕ) (z : Pair) (v : ℚ) :=
  streamed (edges P s) k (fun x => (termRun P z (v,0) t x).trace)

def cubeFee (d s k t a b j : ℕ) :=
  (pointFee d s a b (j+j+0+0) t).stream d (sideCount d s) k

theorem cube_paid (h : QPacket.Encoded P (2^a)) (r : Joint z b) (v : Short u j)
    (s k t : ℕ) :
    Bills (cubeRun P s k t z u) (Stream.out (edges P s) k (realTerm P z (u,0) t))
      (cubeFee d s k t a b j) :=
  Bills.stream (q:=pointFee d s a b (j+j+0+0) t) (g:=realTerm P z (u,0) t)
    (r:=fun x => (termRun P z (u,0) t x).trace) (fun i => (count_edges P s i).le)
    (fun _ e => term_quoted h e r (v.join (Short.zero 0)) t) k

def blockRun (P : QPacket (Fin d)) (r : Radical) (n : ℕ) (f : Fin d → Atom) (e t : ℕ) :=
  let k := scale d e t
  let m := e+k+4
  (rootRun r (e+k+2)).trace.follow (fun z =>
    (weightRun n f m).trace.follow (fun u => cubeRun P (e+(t+1)) k m z u) 2) 4

def blockFee (d n e t a b : ℕ) :=
  let k := scale d e t
  let m := e+k+4
  let q := cubeFee d (e+(t+1)) k m a (rootBits b (e+k+2)) (weightBits d n m)
  let w := weightTime d n m
  let p := 6*(e+k+2)+44
  (q.before w (5*w) (2*weightWord d n m+1) 2).before p (5*p) (2*rootBits b (e+k+2)+1) 4

theorem block_paid (h : QPacket.Encoded P (2^a)) (r : Joint R.2 b)
    (l : f ∈ Fintype.piFinset (fun _ => atoms n)) (e t : ℕ) :
    Bills (blockRun P R n f e t) (block P R (Boundary.multiplier n f) e t)
      (blockFee d n e t a b) := by
  let k := scale d e t
  let m := e+k+4
  unfold blockRun blockFee block
  dsimp only
  refine Bills.before (root_ok r (e+k+2)).paid ?_ 4
  refine Bills.before (weight_ok l m).paid ?_ 2
  exact cube_paid h (approxRoot_size r _) (multiplier_size l _) _ _ _

end ECDLP.Numerics.Cost
