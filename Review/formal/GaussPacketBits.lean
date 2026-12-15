import Review.formal.GaussWordBits

/-!
# Binary exponents for rational packet transforms and their root arguments

The value equalities allow independently checked implementations of
the scalar moves. No quantity in a binary exponent below depends on
the values of the rational pivots.
-/

namespace ECDLP.Gauss.Quotient
variable {d A B J N D S a b e j u : ℕ}


def scalarBits (e a : ℕ) := e+(e+a)+1
def planeBits (b : ℕ) := scalarBits (b*2) b
def phaseBits (e : ℕ) := 1+((1+e)+(1+e))
def encodingBits (e b a : ℕ) :=
  planeBits b + scalarBits (1+e) a + 1 + scalarBits (phaseBits e) (a*2) + 1

theorem Fits.scalar (h : Fits D e) (g : Fits A a) : Fits (QPacket.scalarCap D A) (scalarBits e a) :=
  h.add (h.mul g)

theorem Fits.plane (h : Fits B b) : Fits (QPacket.planeCap B) (planeBits b) :=
  (h.pow 2).scalar h

theorem Fits.phase (h : Fits D e) : Fits (Packet.phaseDen D) (phaseBits e) :=
  two.mul ((two.mul h).mul (two.mul h))

theorem Fits.encoding (h : Fits D e) (f : Fits B b) (g : Fits A a) :
    Fits (QPacket.encodingCap D B A) (encodingBits e b a) :=
  (f.plane.add ((two.mul h).scalar g)).add (h.phase.scalar (g.pow 2))

end ECDLP.Gauss.Quotient

namespace ECDLP.Gauss.QPacket
open Matrix Complex
open ECDLP.Gauss.Quotient (Whole Fits)
open ECDLP.Gauss.Quotient.Ambient (Size)
open ECDLP.Gauss.Packet (Scaled Origin Envelope)
open DLog.RationalInput (value)
open ECDLP.Numerics (Pair)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s t : QPacket ι} {A B D E : ℕ} {q : ℚ} {z : Pair}

open ECDLP.Gauss.Quotient (encodingBits graphBits centerBits planeBits finalMatrixBits
  finalCenterBits shearBits moveCount)
variable {d a b u S N : ℕ} {p r : QPacket (Fin d)} {l k : List (Move (Fin d))}

def commonBits (d a : ℕ) := a*count d
def prefixBits (d a u N : ℕ) :=
  encodingBits (commonBits d a) (graphBits d (commonBits d a) (1+a) u N) (centerBits d (1+a) u N)
def pivotBits (d a u N : ℕ) := planeBits (graphBits d (commonBits d a) (1+a) u N)
def resultBits (d a b u N : ℕ) :=
  encodingBits (commonBits d a) (finalMatrixBits d (commonBits d a) (1+a) b u N)
    (finalCenterBits d (1+a) b u N)
def selectedBits (d a b : ℕ) := resultBits d a b (shearBits d b) (moveCount d b)

theorem Encoded.common_fits (h : Encoded p (2^a)) : Fits p.common (commonBits d a) := by
  have e := h.common_le
  rw [Fintype.card_fin] at e
  exact ((show Fits (2^a) a from le_rfl).pow _).down e

theorem initial_fits (a : ℕ) : Fits (2*2^a) (1+a) :=
  Fits.two.mul (show Fits (2^a) a from le_rfl)

theorem Encoded.prefix_height (h : Encoded p (2^a)) (hs : p.val.Valid)
    (hl : l.length ≤ N) (sm : ∀ m ∈ l, Move.Small S m) (scalar : ∀ m ∈ l, m ≠ .all)
    (f : Fits S u) (hk : k <+: l) (eq : r.val = (p.val.transform k).2) :
    Encoded r (2^(prefixBits d a u N)) := by
  have en := h.origin.prefix hs hl sm scalar hk
  rw [←eq,Fintype.card_fin] at en
  have g := h.common_fits
  have b := initial_fits a
  exact (from_envelope p.common_pos en).mono (g.encoding (g.graph b f d N) (f.center b d N))

theorem Encoded.pivot_height (h : Encoded p (2^a)) (hs : p.val.Valid)
    (hl : l.length ≤ N) (sm : ∀ m ∈ l, Move.Small S m) (scalar : ∀ m ∈ l, m ≠ .all)
    (f : Fits S u) (hk : k <+: l) (i : Fin d)
    (eq : value z = ((p.val.transform k).2.H i i)⁻¹) :
    PairSize z (2^(pivotBits d a u N)) := by
  have e := h.origin.pivot hs hl sm scalar hk i
  dsimp only at e
  rw [←eq,Fintype.card_fin] at e
  obtain ⟨b,E,he,hE,c⟩ := e
  exact (pair_size he hE c b).mono (h.common_fits.graph (initial_fits a) f d N).plane

theorem Encoded.result_height (h : Encoded p (2^a)) (hs : p.val.Valid)
    {F : Frame (Fin d)} (hb : F.Bounded B) (hl : l.length ≤ N)
    (sm : ∀ m ∈ l, Move.Small S m) (scalar : ∀ m ∈ l, m ≠ .all)
    (hu : IsUnit (F.walk l).p.det) (w : Fits B b) (f : Fits S u)
    (eq : r.val = p.val.result F l) : Encoded r (2^(resultBits d a b u N)) := by
  have en := h.origin.result hs hb hl sm scalar hu
  rw [←eq] at en
  have g := h.common_fits
  have i := initial_fits a
  exact (from_envelope p.common_pos en).mono
    (g.encoding (g.finalMatrix i w f d N) (i.finalCenter w f d N))

theorem Encoded.selected_height (h : Encoded p (2^a)) (hs : p.val.Valid)
    {F : Frame (Fin d)} (hf : p.val.Good F) (hb : F.Bounded B) (w : Fits B b)
    (eq : r.val = p.val.result F (F.select B)) : Encoded r (2^(selectedBits d a b)) := by
  obtain ⟨hl,sm,sc,_,hu⟩ := Frame.select_spec hf.1 hf.2.1 hb
  exact h.result_height hs hb (hl.trans (w.moves d)) sm sc hu w (w.shear d) eq

end ECDLP.Gauss.QPacket
