import Review.formal.TateExecOutput
import Review.formal.TateLaurentTable

/-!
# Explicit finite sums and finite difference tables

Only the three materialized vectors are available to the final abstract
table functional. Every entry follows from ordinary integer arithmetic
at the origin and at sums of at most two positive coordinate vectors.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open LaurentReader FourierBox Laurent
variable {I : Type} {H q d : ℕ}

def affine (x : LinearIndex (Fin d)) (v : Vec (Fin d)) : ℤ :=
  x.base + sum (fun i => x.coeff i * v i)

theorem affine_eq (x : LinearIndex (Fin d)) (v : Vec (Fin d)) : affine x v = x.eval v := by
  rw [affine,sum_eq]
  rfl

def expression (u : Job I d) (a : Gates) (b : Choice a) (y : Vec (Ax (Fin d) a))
    (k : Key I) : ℤ :=
  let x := fun j i => affine (u.x j i) (rest y)
  sum fun i : Row a => gate u.g x (a.get i) (b i) (slots y i) k

theorem expression_eq (u : Job I d) (a : Gates) (b : Choice a) : expression u a b = u.expr a b := by
  funext y k
  simp only [expression,affine_eq,sum_eq,Job.expr,entry,Finset.sum_apply]
  rfl

def vectorize (F : Vec (Fin d) → ℤ) (T j a : ℕ) : _root_.Vector ℤ (Probe.cells d) :=
  _root_.Vector.ofFn fun i => ((Probe.address d).symm i).numerator F T j a

theorem value (F : Vec (Fin d) → ℤ) (T j a : ℕ) (x : Probe.Part (Fin d)) :
    Probe.unpack (vectorize F T j a) T x = x.rational (Polar.phase F T j a) := by
  rw [Probe.unpack,vectorize,_root_.Vector.getElem_ofFn,Probe.Part.value]
  simp

theorem symmetric (F : Vec (Fin d) → ℤ) (T j a : ℕ) (i k : Fin d) :
    Probe.unpack (vectorize F T j a) T (.pair k i) =
      Probe.unpack (vectorize F T j a) T (.pair i k) := by
  rw [value,value]
  exact congrArg (fun z => z i k) (Polar.phase F T j a).symm

def summarize (F : Vec (Fin d) → ℤ) (T j a : ℕ) :=
  Probe.decode (vectorize F T j a) T (symmetric F T j a)

theorem summarize_eq (F : Vec (Fin d) → ℤ) (T j a : ℕ) :
    summarize F T j a = Polar.phase F T j a := by
  have m : (summarize F T j a).A = (Polar.phase F T j a).A := by
    ext i k : 1
    exact value F T j a (.pair i k)
  have b : (summarize F T j a).b = (Polar.phase F T j a).b :=
    funext fun i => value F T j a (.axis i)
  have c : (summarize F T j a).c = (Polar.phase F T j a).c := value F T j a .origin
  generalize summarize F T j a = X at *
  generalize Polar.phase F T j a = Y at *
  cases X
  cases Y
  simp_all

def transmit (g : TableOracle) (lo B : Vec (Fin d)) (T : ℕ) (F : Vec (Fin d) → ℤ)
    (j a : ℕ) : ℤ :=
  let x := _root_.Vector.ofFn lo
  let y := _root_.Vector.ofFn B
  g x.get y.get T (summarize F T j a)

theorem transmit_eq (g : TableOracle) (lo B : Vec (Fin d)) (T : ℕ) (F : Vec (Fin d) → ℤ)
    (j a : ℕ) : transmit g lo B T F j a = asOracle g lo B T F j a := by
  have eq (x : Vec (Fin d)) : (_root_.Vector.ofFn x).get = x := by
    funext i
    change (_root_.Vector.ofFn x)[i.val] = x i
    rw [_root_.Vector.getElem_ofFn]
  simp only [transmit,eq,summarize_eq,asOracle_apply]

theorem table_eq {N j a T : ℕ} {F : Vec (Fin d) → ℤ}
    (r : Probe.Probes N F) (hj : j≤N) (ha : a≤N) (len : T≤N) :
    vectorize F T j a = Probe.table r hj ha len := by
  unfold vectorize Probe.table
  congr 1
  funext i
  exact (Integer.Register.exact _).symm

end ECDLP.Tate.Schedule.Exec
