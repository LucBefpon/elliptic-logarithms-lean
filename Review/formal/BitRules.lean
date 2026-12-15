import Review.formal.BitModel

/-!
# Cost-preserving composition of elementary stack traces
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}

namespace Runs

theorem seq (a : Runs p s t i m) (b : Runs q t u j n) :
    Runs (p ▷ₛ q) s u (i+j+1) (max m n) := by
  obtain ⟨_,_,v,x,y⟩ := a
  obtain ⟨_,_,w,z,r⟩ := b
  exact ⟨_,_,v.seq w,by omega,by omega⟩

theorem under (v : Runs p s t i m) (x : Strip) :
    Runs (.under p) (x::s) (x::t) (i+1) (x.length+1+m) := by
  obtain ⟨_,_,v,h,k⟩ := v
  exact ⟨_,_,v.under x,by omega,by omega⟩

theorem peek (f : Option Symbol → Prog) (v : Runs (f x.head?) (x::s) t i m) :
    Runs (.peek f) (x::s) t (i+1) m := by
  obtain ⟨_,_,v,h,k⟩ := v
  exact ⟨_,_,.peek v,by omega,k⟩

theorem stop (h : g x.head? = false) (s : Pile) (p : Prog) :
    Runs (.loop g p) (x::s) (x::s) 1 (mass (x::s)) := ⟨_,_,.stop h,le_rfl,le_rfl⟩

theorem more (v : Runs p (x::s) t i m) (w : Runs (.loop g p) t u j n)
    (h : g x.head? = true) (same : t.length = s.length+1) :
    Runs (.loop g p) (x::s) u (i+j+1) (max m n) := by
  obtain ⟨_,_,v,hv,kv⟩ := v
  obtain ⟨_,_,w,hw,kw⟩ := w
  exact ⟨_,_,.more h v same w,by omega,by omega⟩

theorem unique (v : Runs p s t i m) (w : Runs p s u j n) : t = u := by
  obtain ⟨_,_,v,_⟩ := v
  obtain ⟨_,_,w,_⟩ := w
  exact (v.unique w).1

end Runs

namespace Fast

theorem skip (s : Pile) : Fast .skip s s 1 := ⟨_,_,.skip s,le_rfl⟩
theorem start (s : Pile) : Fast .start s ([]::s) 1 := ⟨_,_,.start s,le_rfl⟩
theorem finish (s : Pile) : Fast .finish ([]::s) s 1 := ⟨_,_,.finish s,le_rfl⟩
theorem put (a : Symbol) (x : Strip) (s : Pile) : Fast (.put a) (x::s) ((a::x)::s) 1 :=
  ⟨_,_,.put a x s,le_rfl⟩
theorem pop (a : Symbol) (x : Strip) (s : Pile) : Fast .pop ((a::x)::s) (x::s) 1 :=
  ⟨_,_,.pop a x s,le_rfl⟩
theorem swap (x y : Strip) (s : Pile) : Fast .swap (x::y::s) (y::x::s) 1 :=
  ⟨_,_,.swap x y s,le_rfl⟩

theorem seq (a : Fast p s t i) (b : Fast q t u j) : Fast (p ▷ₛ q) s u (i+j+1) := by
  obtain ⟨_,_,v,x⟩ := a
  obtain ⟨_,_,w,y⟩ := b
  exact ⟨_,_,.seq v w,by omega⟩

theorem under (v : Fast p s t i) (x : Strip) :
    Fast (.under p) (x::s) (x::t) (i+1) := by
  obtain ⟨_,_,v,h⟩ := v
  exact ⟨_,_,v.under x,by omega⟩

theorem peek (f : Option Symbol → Prog) (v : Fast (f x.head?) (x::s) t i) :
    Fast (.peek f) (x::s) t (i+1) := by
  obtain ⟨_,_,v,h⟩ := v
  exact ⟨_,_,.peek v,by omega⟩

theorem stop (h : g x.head? = false) (s : Pile) (p : Prog) :
    Fast (.loop g p) (x::s) (x::s) 1 := ⟨_,_,.stop h,le_rfl⟩

theorem more (v : Fast p (x::s) t i) (w : Fast (.loop g p) t u j)
    (h : g x.head? = true) (same : t.length = s.length+1) :
    Fast (.loop g p) (x::s) u (i+j+1) := by
  obtain ⟨_,_,v,hv⟩ := v
  obtain ⟨_,_,w,hw⟩ := w
  exact ⟨_,_,.more h v same w,by omega⟩

theorem equal (h : Fast p s t i) (e : t = u) : Fast p s u i := e ▸ h
theorem input (h : Fast p s t i) (e : u = s) : Fast p u t i := e.symm ▸ h

end Fast

infixr:67 " ≫ₛ " => Fast.seq
infixr:67 " ≫ₘ " => Runs.seq

end ECDLP.BitStacks

