import Review.formal.GroupRAMProblem
import Review.formal.GaussRAMMatrix

/-!
The executable box boundary. A single uniform program must work on
all valid digit boxes for all radices reached by the controller, also
on identity points, exceptional data and nonmembers. No mathematical
promise of agreement with a sum is part of this cost interface.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.RadixBox Parameters

abbrev Boxes := ∀ i : Problem, BoxBackend i.bits i.W
abbrev Problem.Digits (i : Problem) := Fin (dim i.bits) → ℤ

structure BoxPlan (B : Boxes) : Prop where
  order : ∀ {ι : Type} {e : Env ι} {r : ι → Problem}, Over Problem.env e r →
    ∀ {n D t : ι → ℕ} {P : ∀ j, (r j).W.Point} {lo len : ∀ j, (r j).Digits},
    PointE e (F:=fun j => (r j).F) (W:=fun j => (r j).W) P →
    NatE e n → NatE e D → ZVecE e lo → ZVecE e len →
    (∀ j, RadixData (r j).bits (r j).F.p (n j) (D j)) →
    (∀ j, ValidBox (D j) (lo j) (len j)) →
    FieldE e (F:=fun j => (r j).F)
      (fun j => (B (r j)).order (n j) (D j) (P j) (t j) (lo j) (len j))
  logarithm : ∀ {ι : Type} {e : Env ι} {r : ι → Problem}, Over Problem.env e r →
    ∀ {n D t : ι → ℕ} {P Q : ∀ j, (r j).W.Point} {lo len : ∀ j, (r j).Digits},
    PointE e (F:=fun j => (r j).F) (W:=fun j => (r j).W) P →
    PointE e (F:=fun j => (r j).F) (W:=fun j => (r j).W) Q →
    NatE e n → NatE e D → ZVecE e lo → ZVecE e len →
    (∀ j, RadixData (r j).bits (r j).F.p (n j) (D j)) →
    (∀ j, ValidBox (D j) (lo j) (len j)) →
    FieldE e (F:=fun j => (r j).F)
      (fun j => (B (r j)).logarithm (n j) (D j) (P j) (Q j) (t j) (lo j) (len j))

end ECDLP.RAM

