import Review.formal.GaussStack
import Review.formal.GaussTraversal

/-!
# Clocked first-order program for depth-first sphere enumeration

A continuation holds only the parent's remaining interval, budget
and coefficient list. Recomputing the center from this record costs
a polynomial amount per visited edge. A sibling iteration is a jump
or a resume. Its counter never increases the active depth.
-/

namespace ECDLP.Gauss.Quotient.Recursion.SearchStack

open ECDLP.Gauss.Stack
open DLog.RationalGeometry (QMat)
open DLog.RationalCenters (blockSq)
open DLog.GramShortest (first vector search consider)

variable {n N a e d h j : ℕ} {G : QMat n}
variable {q E : ℚ} {t : List ℚ} {z y : List ℤ}


structure Cursor where
  weight : ℚ
  tail : List ℚ
  budget : ℚ
  coeff : List ℤ
  left : ℕ

inductive Request where
  | visit (weights : List ℚ) (budget : ℚ) (coeff incumbent : List ℤ)
  | scan (frame : Cursor) (incumbent : List ℤ)

def enter (G : QMat n) : Request → Action Request Cursor (List ℤ)
  | .visit [] _ z y => .done (consider G z y)
  | .visit (q::t) E z y => .jump (.scan ⟨q,t,E,z,(options G z q E).2⟩ y)
  | .scan ⟨_,_,_,_,0⟩ y => .done y
  | .scan ⟨q,t,E,z,j+1⟩ y =>
    .call (.visit t (residual G z q E j) (candidate G z q E j::z) y) ⟨q,t,E,z,j⟩

def program (G : QMat n) : Program Request Cursor (List ℤ) := ⟨enter G,Request.scan⟩

structure Stored (G : QMat n) (c : Cursor) : Prop where
  node : Node G (c.weight::c.tail) c.budget c.coeff
  left : c.left ≤ (options G c.coeff c.weight c.budget).2

def active (G : QMat n) (b : ℕ) : Request → Prop
  | .visit t E z y => Node G t E z ∧ Incumbent y n b
  | .scan c y => Stored G c ∧ Incumbent y n b

def guard (G : QMat n) (N a e : ℕ) : Guard Request Cursor (List ℤ) :=
  ⟨active G (listBits N a e),Stored G,fun y => Incumbent y n (listBits N a e)⟩

def initial (G : QMat n) : Request := .visit (blockSq G) (radius G) [] (List.ofFn (first n))

def Seen (G : QMat n) (N a e : ℕ) (r : Request) (v : Report) (h : ℕ) : Prop :=
  ∃ u, Within (program G) (guard G N a e) r v.best u h ∧ u+2 ≤ 4*v.count

def child (G : QMat n) (q : ℚ) (t : List ℚ) (z : List ℤ) (E : ℚ) (j : ℕ) (y : List ℤ) :=
  measured G t (residual G z q E j) (candidate G z q E j::z) y

theorem cursor_run (r : Node G (q::t) E z) (l : d ≤ (options G z q E).2)
    (v : Report) (b : Incumbent v.best n (listBits N a e))
    (s : ∀ j < d, ∀ y, Incumbent y n (listBits N a e) →
      Seen G N a e (.visit t (residual G z q E j) (candidate G z q E j::z) y)
        (child G q t z E j y) t.length) :
    let x := scan (child G q t z E) d v
    ∃ u, Within (program G) (guard G N a e) (.scan ⟨q,t,E,z,d⟩ v.best) x.best u (t.length+1) ∧
      u+4*v.count ≤ 4*x.count+1 := by
  induction d generalizing v with
  | zero =>
    exact ⟨1,(Within.done (p:=program G) (g:=guard G N a e)
      (a:=.scan ⟨q,t,E,z,0⟩ v.best) (r:=v.best) ⟨⟨r,l⟩,b⟩ rfl b).up le_rfl (Nat.zero_le _),by simp [scan,Nat.add_comm]⟩
  | succ d ih =>
    let m : Cursor := ⟨q,t,E,z,d⟩
    let y := child G q t z E d v.best
    have u₀ : Stored G m := ⟨r,Nat.le_of_succ_le l⟩
    obtain ⟨f,x,c⟩ := s d (Nat.lt_succ_self d) _ b
    obtain ⟨g,w,p⟩ := ih (Nat.le_of_succ_le l) (v.absorb y) x.result
      (fun j h => s j (Nat.lt_succ_of_lt h))
    have step : (program G).enter (.scan ⟨q,t,E,z,d+1⟩ v.best) =
        .call (.visit t (residual G z q E d) (candidate G z q E d::z) v.best) m := rfl
    have z₀ := Within.call (a:=.scan ⟨q,t,E,z,d+1⟩ v.best) (g:=guard G N a e) ⟨⟨r,l⟩,b⟩ step u₀ x w
    simp only [max_self] at z₀
    rw [scan]
    refine ⟨_,z₀,?_⟩
    change g + 4*(v.count+y.count) ≤ _ at p
    change f+2 ≤ 4*y.count at c
    change f+g+2+4*v.count ≤ 4*(scan (child G q t z E) d (v.absorb y)).count+1
    omega

theorem visit_run (r : Node G t E z) (h : Window G N a e)
    (b : Incumbent y n (listBits N a e)) :
    Seen G N a e (.visit t E z y) (measured G t E z y) t.length := by
  induction t generalizing E z y with
  | nil =>
    exact ⟨1,Within.done ⟨r,b⟩ rfl (r.measured h _ b).size,by simp [measured]⟩
  | cons q t ih =>
    obtain ⟨f,g,w⟩ := cursor_run r le_rfl ⟨y,1,1⟩ b
      (fun j p y l => ih (r.child j p) l)
    rw [measured,List.length_cons]
    refine ⟨_,Within.jump ⟨r,b⟩ rfl g,?_⟩
    change f+1+2 ≤ 4*(scan (child G q t z E) (options G z q E).2 ⟨y,1,1⟩).count
    change f+4*1 ≤ _ at w
    omega

theorem within {G : QMat (n+1)} (h : Window G N a e) :
    Within (program G) (guard G N a e) (initial G) (fullReport G).best
      (4*DLog.QuasiNodes.nodes G) N := by
  obtain ⟨t,r,c⟩ := visit_run Node.start h (incumbent_seed _ _)
  have z := h.traversal.2.1
  change t+2 ≤ 4*(fullReport G).count at c
  rw [z] at c
  exact r.up (by omega) (h.range.squares.1.le.trans h.rank)

theorem execute {G : QMat (n+1)} (h : Window G N a e) (p : 4*DLog.QuasiNodes.nodes G ≤ d) :
    ∃ y, (program G).execute d (initial G) = finish y ∧ vector (n+1) y = search G ∧
    ∀ i, Live (guard G N a e) N ((program G).execute i (initial G)) :=
  ⟨_,(within h).terminal p,h.traversal.1,(within h).live⟩

end ECDLP.Gauss.Quotient.Recursion.SearchStack
