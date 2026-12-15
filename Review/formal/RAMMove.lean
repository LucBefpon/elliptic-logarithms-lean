import Review.formal.RAMPacketSize

/-!
# Dispatch and prefix semantics for a scalar Fourier word
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}
variable {x y : ι → ℤ}
variable {p q : ι → ℚ}
open Finset ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
variable {n : ι → ℕ}
open ECDLP.Gauss ECDLP.Numerics ECDLP.Numerics.Cost DLog.Exponentials DLog.Constants
open Matrix
open scoped Matrix
variable {m d t k l : ι → ℕ}
variable {P : ∀ i, QPacket (Fin (d i))} {z : ∀ i, Fin (d i) → ℤ}
variable {a b : ι → Pair} {w : ι → Radical}
variable {L Y : ∀ i, Fin (d i) → ℚ} {φ : ∀ i, Phi (d i)} {B : ι → ℕ}
open DLog.FastMatrix (tabulate tabulate_eq)
open QPacket
variable {U V : ∀ i, ZMat (d i)} {H : ∀ i, Pmat (d i)}
variable {i₀ : ∀ i, Fin (d i)}
variable {M : ∀ i, Move (Fin (d i))} {l₀ : ∀ i, Word (d i)}
variable {F : ∀ i, Frame (Fin (d i))}

namespace Fourier

def reg {d : ℕ} (r : Radical) (p : QPacket (Fin d)) : Data :=
  .pair (radicalData r) (packetData p)

def step {d : ℕ} (r : Radical) (p : QPacket (Fin d)) : Move (Fin d) → Data
  | .all => reg r p
  | .one i => reg (attach r (recip (p.H i i))) (p.turn i)
  | .shear K _ => reg r (p.slide K)

def sample {d : ℕ} (p : QPacket (Fin d)) (l : Word d) : Data :=
  reg (foldRoot (p.run l).1) (p.run l).2

def kind {d : ℕ} : Move (Fin d) → ℕ
  | .all => 0
  | .one _ => 0
  | .shear _ _ => 1

theorem next {d : ℕ} (p : QPacket (Fin d)) (l : Word d) (m : Move (Fin d)) :
    step (foldRoot (p.run l).1) (p.run l).2 m = sample p (l++[m]) := by
  cases m <;> simp only [step,sample,QPacket.append,QPacket.run,foldRoot,List.foldl_append,
    List.foldl_cons,List.foldl_nil,QPacket.cache_eq]

theorem runStep (h : NatE e d) (p : Poly e.s d) (wE : RadicalE e w) (packet : PacketE e P)
    (mov : MoveE e M) (sc : ∀ i, M i ≠ .all) :
    Build e (fun i => step (w i) (P i) (M i)) := by
  have k : NatE e (fun i => kind (M i)) :=
    mov.getFirst.congr (fun i => by dsimp only;cases M i <;> rfl)
  let cond (i : ι) := kind (M i)=0
  apply Build.branch cond (k.eq (NatE.lit _ 0))
  · have r (i : Subtype cond) : ∃ j, M i.val = .one j := by
      have t : kind (M i.val)=0 := i.property
      cases z : M i.val with
      | all => exact (sc _ z).elim
      | one j => exact ⟨j,rfl⟩
      | shear K g => simp [z,kind] at t
    choose j u using r
    have l := Over.restrict e cond
    have idx : NatE (e.pull (Subtype.val : Subtype cond → ι)) (fun i => (j i).val) := by
      apply (mov.getSecond.lift l).congr
      intro i
      simp only [u,moveData,Data.second_pair]
    have a : PairE (e.pull (Subtype.val : Subtype cond → ι))
        (fun i => (P i.val).H (j i) (j i)) :=
      (packet.H.lift l).get j j idx idx
    have f := (packet.lift l).turn (h.lift l) (l.poly p) idx
    have root := RadicalE.attach (wE.lift l) a.recip
    apply Build.congr (root.pair f)
    intro i
    simp only [u,step,reg]
  · have r (i : {i // ¬ cond i}) :
        ∃ K : ZMat (d i.val), ∃ a : Kᵀ=K, M i.val=.shear K a := by
      have t : ¬kind (M i.val)=0 := i.property
      cases z : M i.val with
      | all => exact (sc _ z).elim
      | one j => simp [z,kind] at t
      | shear K g => exact ⟨K,g,rfl⟩
    choose K s u using r
    have l := Over.restrict e (fun i => ¬cond i)
    have km : ZMatE (e.pull (Subtype.val : {i // ¬cond i} → ι)) K := by
      apply Build.congr (mov.getSecond.lift l)
      intro i
      simp only [u,moveData,Data.second_pair]
    have f := (packet.lift l).slide km (h.lift l) (l.poly p)
    apply Build.congr ((wE.lift l).pair f)
    intro i
    simp only [u,step,reg]

end Fourier

end ECDLP.RAM

