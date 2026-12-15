import Review.formal.TateLaurentPacket
import Review.formal.TateLaurentOracle

/-!
# Exact row-major table for the numerical oracle
The transmitted matrix, vector, and constant share a single integer
denominator. The tabulation retains no closure over the input formula.
-/
namespace ECDLP.Tate.Schedule.LaurentReader.Probe
set_option autoImplicit false
open Integer Laurent FourierBox
variable {d N j a T : Nat} {F : Vec (Fin d) → Int}

def cells (d : Nat) := d*d+d+1

def address (d : Nat) : Part (Fin d) ≃ Fin (cells d) :=
  let e : Part (Fin d) ≃ ((Fin d × Fin d) ⊕ Fin d) ⊕ Unit :=
    { toFun := fun x => match x with
        | .pair i k => .inl (.inl (i,k))
        | .axis i => .inl (.inr i)
        | .origin => .inr ()
      invFun := fun x => match x with
        | .inl (.inl (i,k)) => .pair i k
        | .inl (.inr i) => .axis i
        | .inr _ => .origin
      left_inv := by intro x; cases x <;> rfl
      right_inv := by rintro ((⟨_,_⟩|_)|_) <;> rfl }
  let p := (Equiv.sumCongr (finProdFinEquiv (m:=d) (n:=d)) (Equiv.refl (Fin d))).trans
    finSumFinEquiv
  e.trans ((Equiv.sumCongr p finOneEquiv.symm).trans finSumFinEquiv)

variable (r : Probes N F) (hj : j≤N) (ha : a≤N) (len : T≤N)

def slot (i : Fin (cells d)) := (packetEntry r hj ha len ((address d).symm i)).code

def table : _root_.Vector Int (cells d) :=
  _root_.Vector.ofFn fun i => (slot r hj ha len i).run

def look (x : Part (Fin d)) := (table r hj ha len)[(address d x).val]

theorem look_eq (x : Part (Fin d)) : look r hj ha len x = x.numerator F T j a := by
  rw [look,table,_root_.Vector.getElem_ofFn,slot,Register.exact]
  simp

def rational (x : Part (Fin d)) := (look r hj ha len x:ℚ)/T

theorem rational_eq (x : Part (Fin d)) :
    rational r hj ha len x=x.rational (Polar.phase F T j a) := by
  rw [rational,look_eq,Part.value]

def phase : ECDLP.Quadratic (Fin d) where
  A := Matrix.of fun i k => rational r hj ha len (.pair i k)
  symm := by
    ext i k : 1
    rw [Matrix.transpose_apply,Matrix.of_apply,Matrix.of_apply,rational_eq,rational_eq]
    exact congrArg (fun x => x i k) (Polar.phase F T j a).symm
  b i := rational r hj ha len (.axis i)
  c := rational r hj ha len .origin

theorem phase_eq : phase r hj ha len = Polar.phase F T j a := by
  have e : (fun x => rational r hj ha len x) = Part.rational (Polar.phase F T j a) :=
    funext (rational_eq r hj ha len)
  have u : (phase r hj ha len).A=(Polar.phase F T j a).A := by
    ext i k : 1
    exact congrFun e (.pair i k)
  have v : (phase r hj ha len).b=(Polar.phase F T j a).b :=
    funext fun i => congrFun e (.axis i)
  have w : (phase r hj ha len).c=(Polar.phase F T j a).c := congrFun e .origin
  exact (by
    generalize phase r hj ha len=X at *
    generalize Polar.phase F T j a=Y at *
    cases X
    cases Y
    simp_all)

def unpack (M : _root_.Vector Int (cells d)) (T : Nat) (x : Part (Fin d)) :=
  (M[(address d x).val]'(address d x).isLt:ℚ)/T

def decode (M : _root_.Vector Int (cells d)) (T : Nat)
    (e : ∀ i k, unpack M T (.pair k i) = unpack M T (.pair i k)) :
    ECDLP.Quadratic (Fin d) where
  A := Matrix.of fun i k => unpack M T (.pair i k)
  symm := by ext i k : 1; exact e i k
  b i := unpack M T (.axis i)
  c := unpack M T .origin

def call (g : TableOracle) (lo B : Vec (Fin d)) :=
  let x := _root_.Vector.ofFn lo
  let y := _root_.Vector.ofFn B
  let M := table r hj ha len
  let p := decode M T (fun i k => congrArg (fun z => z i k) (phase r hj ha len).symm)
  g x.get y.get T p

theorem call_eq (g : TableOracle) (lo B : Vec (Fin d)) :
    call r hj ha len g lo B = asOracle g lo B T F j a := by
  have eq (f : Vec (Fin d)) : (_root_.Vector.ofFn f).get = f := by
    funext i
    change (_root_.Vector.ofFn f)[i.val] = f i
    rw [_root_.Vector.getElem_ofFn]
  simp only [call,eq]
  change g lo B T (phase r hj ha len) = _
  rw [phase_eq,asOracle_apply]

end ECDLP.Tate.Schedule.LaurentReader.Probe
