import Review.formal.RAMMove

/-!
# A single program for the complete Fourier word

A bounded scan obtains the length from the word. The iterator uses
an encoded radical and packet, never a list of previous packets.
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

theorem WordE.encoded (h : WordE e l₀) :
    ListE e (fun i => (l₀ i).map moveData) := h

theorem WordE.length (h : WordE e l₀) (u : NatE e n) (p : Poly e.s n)
    (l : ∀ i, (l₀ i).length ≤ n i) : NatE e (fun i => (l₀ i).length) :=
  (h.encoded.length u p.time (fun i => by rw [List.length_map];exact l i)).congr
    (fun _ => List.length_map _)

theorem WordE.read (h : WordE e l₀) (u : NatE e n) (l : ∀ i, n i < (l₀ i).length) :
    MoveE e (fun i => (l₀ i)[n i]'(l i)) :=
  (h.encoded.get u (fun i => by rw [List.length_map];exact l i)).congr
    fun i => by simp only [List.getElem_map]

namespace Fourier

theorem boundPrefix {d a b B : ℕ} {p : QPacket (Fin d)} {F : Frame (Fin d)}
    (h : Encoded p (2^a)) (v : p.val.Valid) (g : p.val.Good F)
    (hf : F.Bounded B) (l : Fits B b)
    (k : Word d) (r : k <+: F.select B) :
    Joint (foldRoot (p.run k).1).2 (radicalBits d a b) := by
  have e := word_size h v g hf l
  have sub : (p.run k).1 <+: (p.run (F.select B)).1 := by
    obtain ⟨t,ht⟩ := r
    rw [←ht,QPacket.append]
    exact List.prefix_append _ _
  obtain ⟨hl,_,sc,_⟩ := Frame.select_spec g.1 g.2.1 hf
  have len := sub.length_le.trans
    ((p.run_eq v sc).2.2.2.trans (hl.trans (l.moves d)))
  exact (folded (l:=(p.run k).1) (fun z w => e.2.1 z (sub.subset w))).up
    (Nat.mul_le_mul_right _ len)

def states (P : ∀ i, QPacket (Fin (d i))) (L : ∀ i, Word (d i)) (i : ι) (k : ℕ) :=
  sample (P i) ((L i).take k)

theorem room (h : PacketE e P) (u : NatE e d) (p : Poly e.s d)
    (b : NatE e B) (v : ∀ i, (P i).val.Valid)
    (g : ∀ i, (P i).val.Good (F i)) (hf : ∀ i, (F i).Bounded (B i)) :
    let L := fun i => (F i).select (B i)
    ShortStates e (fun i => (L i).length) (states P L) := by
  obtain ⟨k,r,a⟩ := h.encoded u p
  let L := fun i => (F i).select (B i)
  let N := fun i => (L i).length
  let y := fun j : Rows N => (P (row j)).run ((L (row j)).take (col j))
  have l (i : ι) : Fits (B i) (bits (B i)) := two_budget le_rfl
  have q := poly_pull (wordPoly p r b.width) (row (n:=N))
  have t := poly_pull (radicalPoly p r b.width) (row (n:=N))
  have x := polyPacket (P:=fun j => (y j).2) (poly_pull p row) q
    (fun j => (word_size (a _) (v _) (g _) (hf _) (l _)).1 _ (List.take_prefix _ _))
  have z := poly_radical (w:=fun j => foldRoot (y j).1) t
    (fun j => boundPrefix (a _) (v _) (g _) (hf _) (l _) _ (List.take_prefix _ _))
  exact (z.add x).add (Bound.lit _ 1)

theorem evaluate (h : PacketE e P) (q : WordE e l₀)
    (u : NatE e d) (p : Poly e.s d)
    (len : NatE e (fun i => (l₀ i).length)) (t : Poly e.s (fun i => (l₀ i).length))
    (s : ShortStates e (fun i => (l₀ i).length) (states P l₀))
    (sc : ∀ i m, m ∈ l₀ i → m ≠ .all) :
    Build e (fun i => sample (P i) (l₀ i)) := by
  have seed : Build e (fun i => states P l₀ i 0) := by
    have a : RadicalE e (fun _ => (false,1,0)) :=
      (BoolE.lit e false).pair (PairE.lit e (1,0))
    apply Build.congr (a.pair h)
    intro i
    simp only [states,List.take_zero,sample,QPacket.run,reg,foldRoot,List.foldl_nil]
  have step : Build (visit len s) (fun j => states P l₀ (row j) (col j+1)) := by
    let N := fun i => (l₀ i).length
    let y := fun j : Rows N => (P (row j)).run ((l₀ (row j)).take (col j))
    have w := visit_over len s
    have l : WordE (visit len s) (fun j => l₀ (row j)) := q.lift w
    have m := l.read (visit_index len s) (fun j => col_lt j)
    have r : RadicalE (visit len s) (fun j => foldRoot (y j).1) := (visit_state len s).fst
    have a : PacketE (visit len s) (fun j => (y j).2) := (visit_state len s).snd
    apply (runStep (u.lift w) (w.poly p) r a m
      (fun j => sc _ _ (List.getElem_mem (col_lt j)))).congr
    intro j
    simp only [states,List.take_succ_eq_append_getElem (col_lt j)]
    exact next _ _ _
  exact (Build.fold len t.time (states P l₀) seed s step).congr fun i =>
    by simp only [states,List.take_length]

end Fourier

theorem PacketE.finish (h : PacketE e P) (u : NatE e d) (p : Poly e.s d)
    (b : NatE e B) (v : ∀ i, (P i).val.Valid)
    (g : ∀ i, (P i).val.Good (F i)) (hf : ∀ i, (F i).Bounded (B i))
    (q : WordE e (fun i => (F i).select (B i)))
    (a : ZMatE e (fun i => ((F i).eval ((F i).select (B i))).pᵀ))
    (a' : ZMatE e (fun i => QPacket.inverse ((F i).eval ((F i).select (B i))).pᵀ)) :
    let S i := (P i).finish (F i) ((F i).select (B i))
    RadicalE e (fun i => (S i).1) ∧ PacketE e (fun i => (S i).2) := by
  let L := fun i => (F i).select (B i)
  have m := p.moves b.width
  have x (i) := Frame.select_spec (g i).1 (g i).2.1 (hf i)
  have l (i : ι) : Fits (B i) (bits (B i)) := two_budget le_rfl
  have len (i) : (L i).length ≤ moveCount (d i) (bits (B i)) := (x i).1.trans ((l i).moves _)
  have n := q.length (moveCode u b.bitLength) m len
  have t : Poly e.s (fun i => (L i).length) := m.down len
  have r := Fourier.evaluate h q u p n t (Fourier.room h u p b v g hf) (fun i => (x i).2.2.1)
  have packet : PacketE e (fun i => ((P i).run (L i)).2) := r.snd
  exact ⟨r.fst,packet.changeBasis a a' u p⟩

end ECDLP.RAM

