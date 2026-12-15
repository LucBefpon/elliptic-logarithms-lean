import Review.formal.NumericalInitialSize

/-!
# Complete prefix bounds, including the folded radical
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Matrix Finset
open scoped Matrix
variable {d : ℕ} {p : Phi d} {w₀ x : Vec d} {P : QPacket (Fin d)}

open QPacket
variable {F : Frame (Fin d)} {B : ℕ}

def wordBits (d a b : ℕ) := prefixBits d a (shearBits d b) (moveCount d b)

def turnBits (d a b : ℕ) := 4*pivotBits d a (shearBits d b) (moveCount d b)

def radicalBits (d a b : ℕ) := moveCount d b * (turnBits d a b+1)

theorem word_size (h : QPacket.Encoded P (2^a)) (v : P.val.Valid)
    (g : P.val.Good F) (hf : F.Bounded B) (l : Fits B b) :
    let L := F.select B
    (∀ k, k <+: L → QPacket.Encoded (P.run k).2 (2^wordBits d a b)) ∧
    (∀ z ∈ (P.run L).1, Joint z (turnBits d a b)) ∧
    Joint (P.finish F L).1.2 (radicalBits d a b) ∧
    QPacket.Encoded (P.finish F L).2 (2^selectedBits d a b) := by
  obtain ⟨hl,sm,sc,_,hu⟩ := Frame.select_spec g.1 g.2.1 hf
  have hp (k) (hk : k <+: F.select B) : (P.run k).2.val = (P.val.transform k).2 :=
    (P.run_eq v (fun m hm => sc m (hk.subset hm))).1
  have piv (z : Pair) (hz : z ∈ (P.run (F.select B)).1) : Joint z (turnBits d a b) := by
    obtain ⟨k,hk,i,rfl⟩ := P.source _ _ hz
    apply Joint.fromSize
    apply h.pivot_height v (hl.trans (l.moves d)) sm sc (l.shear d) hk i
    rw [value_recip,←hp k hk]
    rfl
  exact ⟨fun k hk => h.prefix_height v (hl.trans (l.moves d)) sm sc (l.shear d) hk (hp k hk),
    piv,(folded piv).up (Nat.mul_le_mul_right _
      ((P.run_eq v sc).2.2.2.trans (hl.trans (l.moves d)))),
    h.selected_height v g hf l (P.finish_eq v sc hu).1⟩

def frameLimit (d a : ℕ) := frameBits d (controlBits d a)
def outputBits (d a : ℕ) := selectedBits d (initBits d a) (frameLimit d a)
def rootLimit (d a : ℕ) := radicalBits d (initBits d a) (frameLimit d a)

abbrev tileFrame (p : Phi d) (w : Vec d) := Ambient.cachedFrame w (-p.A)
abbrev tileBound (w : Vec d) := Packet.cap d (control w)

theorem frame_size (h : InRange p a) (hw : ∀ i, Short (w₀ i) a)
    (hx : ∀ i, Short (x i) a) (pos : ∀ i, 0 < w₀ i)
    (small : ∀ i j, |p.A i j| ≤ 2) :
    let F := tileFrame p w₀
    let B := tileBound w₀
    let P := initial p w₀ x
    let R := P.finish F (F.select B)
    F.Bounded B ∧ Fits B (frameLimit d a) ∧ (F.select B).length ≤ moveCount d (frameLimit d a) ∧
    Joint R.1.2 (rootLimit d a) ∧ QPacket.Encoded R.2 (2^outputBits d a) ∧
    gain P ≤ gainLimit d (initBits d a) := by
  have nz : ∀ i, w₀ i ≠ 0 := fun i => (pos i).ne'
  have sym : (-p.A)ᵀ = -p.A := by rw [transpose_neg,p.symm]
  have g : (initial p w₀ x).val.Good (tileFrame p w₀) := by
    rw [tileFrame,Ambient.cachedFrame_eq]
    exact Ambient.good nz sym (aligned _ _ _)
  have v : (initial p w₀ x).val.Valid := by
    rw [initial_eq]
    exact p.valid (fun i => by exact_mod_cast pos i) _
  have hf := Packet.bounded_frame v g (controlled _ _ _ nz small)
  rw [Fintype.card_fin] at hf
  have l := (control_size hw).frame d
  have e := initial_size h hw hx
  exact ⟨hf,l,(Frame.select_spec g.1 g.2.1 hf).1.trans (l.moves d),
    (word_size e v g hf l).2.2.1,(word_size e v g hf l).2.2.2,gain_size e⟩

end ECDLP.Numerics.Cost
