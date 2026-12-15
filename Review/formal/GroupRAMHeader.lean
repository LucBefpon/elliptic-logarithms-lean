import Review.formal.GroupRAMProblem
import Review.formal.BitWire

/-!
An optional public cardinality header. This is fully redundant with p and
the degree. A program using the compact representation can ignore it.
-/
namespace ECDLP.RAM.Problem
set_option autoImplicit false
open Gauss.Growth

def header (i : Problem) : Data := .pair (.n i.F.q) i.input

theorem header_size : Poly scale (fun i => i.header.size) :=
  pair_size scale.input input_size

def headerEnv : Env Problem := ⟨scale,header,header_size⟩

theorem discardHeader : Over env headerEnv id := ⟨rfl,(Build.arg headerEnv).snd⟩

end ECDLP.RAM.Problem
