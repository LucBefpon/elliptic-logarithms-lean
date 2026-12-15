import Review.formal.GaussRAMNode

/-!
# Polynomial live-record sizes for exact sphere enumeration
-/
namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}

open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.RationalGeometry (QMat QV)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
variable {G : ∀ i, QMat (n i)} {s : Scale ι}
variable {b h N a u : ι → ℕ}

local macro "psize" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

open DLog.GramShortest (first normSq vector consider bounds search)
open DLog.RationalCenters (blockCenter blockSq minor update)
open DLog.RationalGeometry (inverse)
open ECDLP.Gauss.Stack

namespace SearchCode
open ECDLP.Gauss.Quotient.Recursion.SearchStack


abbrev Visit := List ℚ × ℚ × List ℤ × List ℤ
abbrev Scan := Cursor × List ℤ

def fields : Request → Visit ⊕ Scan
  | .visit t E z y => .inl (t,E,z,y)
  | .scan c y => .inr (c,y)

def header (t : List ℚ) (E : ℚ) (z : List ℤ) :=
  Data.pair (listData encQ t) (.pair (encQ E) (coeffData z))
def visitData (x : Visit) := Data.pair (header x.1 x.2.1 x.2.2.1) (coeffData x.2.2.2)
def cursorData (c : Cursor) :=
  Data.pair (header (c.weight::c.tail) c.budget c.coeff) (.n c.left)
def scanData (s : Scan) := Data.pair (cursorData s.1) (coeffData s.2)

def code : Encoders Request Cursor (List ℤ) :=
  ⟨fun r => tagged visitData scanData (fields r), cursorData,coeffData⟩

def headerSize (N a u : ℕ) :=
  let w := squareBits N a u
  vectorSize N (rationalSize w w) + (rationalSize a (remainingBits N a u) +
    coeffSize N (listBits N a u) + 1) + 1

def fieldSize (N a u : ℕ) :=
  let b := listBits N a u
  headerSize N a u + (b+4)+1 + coeffSize N b + 4

theorem field_poly (p : Poly s N) (v : Poly s a) (w : Poly s u) :
    Poly s (fun i => fieldSize (N i) (a i) (u i)) := by
  have c := p.coefficients v w
  have g := poly_coeffSize p c
  have t := p.holder v w
  have l := poly_vectorSize p (poly_rationalSize (t.add t) (t.add t))
  have k := poly_rationalSize v (p.residuals v w)
  unfold fieldSize headerSize squareBits
  psize

section
variable {n N a u : ℕ} {G : QMat n} {t : List ℚ} {x : ℚ} {z : List ℤ} {c : Cursor}

theorem header_size (h : Window G N a u) (r : Node G t x z) :
    (header t x z).size ≤ headerSize N a u := by
  obtain ⟨l,g,b⟩ := r.uniform h
  have j := r.prefix h
  have q := (Nat.le_add_left _ _).trans (j.length.le.trans h.rank)
  have d := typedList_bound (c:=encQ) (l:=t) q
    (fun y z => encQ_digit (h.range.squares.2 y (j.subset _ z)))
  exact Nat.add_le_add_right (Nat.add_le_add d
    (Nat.add_le_add_right (Nat.add_le_add (encQ_digit g) (coeff_size l b)) 1)) 1

theorem cursor_size (h : Window G N a u) (v : Stored G c) :
    (cursorData c).size ≤ headerSize N a u + (listBits N a u+4)+1 := by
  have y := (v.node.local_bounds h).2.2.length.down v.left
  exact Nat.add_le_add_right (Nat.add_le_add (header_size h v.node)
    (Nat.add_le_add_right (bits_upper y) 1)) 1

theorem incumbent_size (h : Window G N a u) (v : Incumbent z n (listBits N a u)) :
    (coeffData z).size ≤ coeffSize N (listBits N a u) :=
  coeff_size (v.length.le.trans h.rank) v.size

theorem sizes (h : Window G N a u) : Sizes (guard G N a u) code (fieldSize N a u) := by
  simp only [fieldSize]
  constructor
  · intro r v
    cases r with
    | visit t E z y =>
      change Node G t E z ∧ Incumbent y n (listBits N a u) at v
      have d := header_size h v.1
      have b := incumbent_size h v.2
      change 2+((header t E z).size+(coeffData y).size+1)+1 ≤ _
      omega
    | scan c y =>
      change Stored G c ∧ Incumbent y n (listBits N a u) at v
      have d := cursor_size h v.1
      have b := incumbent_size h v.2
      change 2+((cursorData c).size+(coeffData y).size+1)+1 ≤ _
      omega
  · intro c v
    have d := cursor_size h v
    change (cursorData c).size ≤ _
    omega
  · intro y v
    have b := incumbent_size h v
    change (coeffData y).size ≤ _
    omega

end
end SearchCode
end ECDLP.RAM
