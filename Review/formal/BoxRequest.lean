import Review.formal.BoxProgram
import Review.formal.GroupRAMEncoding

/-!
# The standalone quadratic-sum problem
A symmetric rational matrix, an arbitrary rational linear term and
constant, signed lower limits and positive lengths, and a precision
in binary. The complexity parameter counts its value, as usual for
an absolute-precision request. The input contains no reduction advice.
-/
namespace ECDLP.BoxSum
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM ECDLP.Numerics
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Numerics.Cost
open Finset Matrix
open scoped Matrix

open ECDLP.BitStacks (binaryWord binary_injective)

structure Request where
  d : ℕ
  t : ℕ
  p : Phi d
  lo : Fin d → ℤ
  B : Fin d → ℤ
  positive : ∀ j, 0 < B j

def respond (q : Request) := evaluate q.p q.lo q.B q.t
def response (z : ℚ × ℚ) := binaryWord (answerData z)

private theorem signed_inj : Function.Injective encI := by
  intro x y e
  simp only [encI,Data.pair.injEq,Data.n.injEq] at e
  omega

private theorem rational_inj : Function.Injective encQ := by
  intro x y e
  exact Rat.ext (signed_inj (Data.pair.inj e).1) (Data.n.inj (Data.pair.inj e).2)

theorem response_inj : Function.Injective response := by
  intro x y e
  obtain ⟨a,b⟩ := Data.pair.inj (binary_injective e)
  exact Prod.ext (rational_inj a) (rational_inj b)

namespace Request

def data (q : Request) : Data :=
  .pair (.n q.d) (.pair (.n q.t) (.pair (matrixData encQ q.p.A)
    (.pair (vectorData encQ q.p.b) (.pair (encQ q.p.c)
      (.pair (vectorData encI q.lo) (vectorData encI q.B))))))

def query (q : Request) := binaryWord q.data
def length (q : Request) := q.query.length + q.t + 2

theorem room (q : Request) : q.data.size ≤ q.length :=
  (binary_lower _).trans (by unfold length query; omega)

theorem lower (q : Request) : q.d+1 ≤ q.length := by
  have z : q.d ≤ (vectorData encI q.lo).size := by
    unfold vectorData table
    simpa only [List.length_ofFn] using
      pack_length (List.ofFn fun i => encI (q.lo i))
  apply le_trans _ q.room
  simp only [data,Data.size_pair]
  omega

private theorem vec_inj {α : Type} {f : α → Data} (g : Function.Injective f)
    {d : ℕ} {x y : Fin d → α} (h : vectorData f x = vectorData f y) : x=y :=
  funext fun j => g (congrFun (table_injective h) j)

private theorem mat_inj {d : ℕ} {x y : Matrix (Fin d) (Fin d) ℚ}
    (h : matrixData encQ x = matrixData encQ y) : x=y :=
  Matrix.ext fun i j => congrFun (vec_inj rational_inj
    (congrFun (table_injective h) i)) j

theorem data_inj : Function.Injective data := by
  rintro ⟨d,t,⟨A,_,b,c⟩,l,B,_⟩ ⟨d',t',⟨A',_,b',c'⟩,l',B',_⟩ h
  simp only [data,Data.pair.injEq,Data.n.injEq] at h
  obtain ⟨rfl,rfl,u,v,w,x,y⟩ := h
  obtain rfl := mat_inj u
  obtain rfl := vec_inj rational_inj v
  obtain rfl := rational_inj w
  obtain rfl := vec_inj signed_inj x
  obtain rfl := vec_inj signed_inj y
  rfl

theorem query_inj : Function.Injective query := binary_injective.comp data_inj

end Request

end ECDLP.BoxSum

