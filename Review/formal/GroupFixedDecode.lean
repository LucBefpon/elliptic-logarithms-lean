import Review.formal.GroupFixed
import Review.formal.GaussRAMMatrix

/-!
# Decoding the fixed-width representation as first-order instructions
-/
namespace ECDLP.Fixed
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM
open ECDLP.BitStacks (binaryWord binary_length num num_high num_short)
open WeierstrassCurve

theorem size : Poly Problem.scale (fun i => (input i).size) :=
  ((Bound.lit _ 64).mul Problem.scale.input).down
    (fun i => (tree i).2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))

def env : Env Problem := ⟨Problem.scale,input,size⟩

theorem base : NatE env (fun i => i.F.p) := (Build.arg env).fst.fst
theorem degree : NatE env (fun i => i.F.degree) := (Build.arg env).fst.snd.fst

theorem marker : NatE env (fun i => 2^bits i.F.p) :=
  (NatE.lit env 2).pow base.bitLength Problem.prime_bits

theorem strip (x : ∀ i : Problem, Fin i.F.degree → ZMod i.F.p)
    (h : Build env (fun i => block i.F (x i))) :
    Build env (fun i => table fun j => .n (x i j).val) := by
  apply Build.tabulate degree Problem.length
  have w := tab_over degree
  have v : NatE (tab degree) (fun t => code t.1.F.p (x t.1 t.2).val) :=
    Build.lookup (e:=tab degree) (n:=fun t => t.1.F.degree) (F:=fun t j => .n (code t.1.F.p (x t.1 j).val))
      (h.lift w) (fun t => t.2) (tab_index degree)
  exact NatE.congr (v.sub (marker.lift w)) (fun _ => Nat.add_sub_cancel ..)

theorem unmark (x : ∀ i : Problem, i.F.K)
    (h : Build env (fun i => value (F:=i.F) (x i))) :
    FieldE env (F:=Problem.F) x :=
  strip (fun i => (x i).get) h

theorem unpoint (P : ∀ i : Problem, i.W.Point)
    (h : Build env (fun i => point (F:=i.F) (P i))) :
    PointE env (F:=Problem.F) (W:=Problem.W) P :=
  h.fst.pair ((unmark (fun i => Extension.x (P i)) h.snd.fst).pair
    (unmark (fun i => Extension.y (P i)) h.snd.snd))

theorem uncurve : CurveE env (F:=Problem.F) Problem.W := by
  have h : Build env (fun i => curve (F:=i.F) i.W) := (Build.arg env).snd.fst
  unfold curve at h
  exact (unmark (fun i => i.W.a₁) h.fst).pair
    ((unmark (fun i => i.W.a₂) h.snd.fst).pair
    ((unmark (fun i => i.W.a₃) h.snd.snd.fst).pair
    ((unmark (fun i => i.W.a₄) h.snd.snd.snd.fst).pair
    (unmark (fun i => i.W.a₆) h.snd.snd.snd.snd))))

theorem decode : Build env Problem.input := by
  have h : Build env input := Build.arg env
  have a := strip (fun i j => i.F.c[j.val]) h.fst.snd.snd
  exact (base.pair (degree.pair a)).pair (uncurve.pair
    ((unpoint Problem.P h.snd.snd.fst).pair (unpoint Problem.Q h.snd.snd.snd)))

theorem covers : Over Problem.env env id := ⟨rfl,decode⟩

theorem injective : Function.Injective input := by
  obtain ⟨c,o,_⟩ := decode
  intro i j h
  apply Problem.input_injective
  rw [←o,←o]
  change (c.eval (input i)).out = (c.eval (input j)).out
  rw [h]

#print axioms decode

end ECDLP.Fixed

