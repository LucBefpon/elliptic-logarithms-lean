import Review.formal.TateExecAccess

/-!
# Arithmetic numbering of the finite sets used by the scalar schedules

All lengths are formulas in the input axis count or in the number of
rows. In particular the generator never needs the cardinality of a
function space as a runtime argument. Digits use ordinary division and
remainder and their inverse uses a single descending scalar sum.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open Transfer
variable {I K : Type} {m r l n d : ℕ}

def digits (r m : ℕ) : Fin (r^m) ≃ (Fin m → Fin r) where
  toFun j i := ⟨j.val / r^i.val % r, by
    change (finFunctionFinEquiv.symm j i).val < r
    exact Fin.isLt _⟩
  invFun f := ⟨sum (fun i => (f i).val * r^i.val), by
    rw [sum_eq]
    exact (finFunctionFinEquiv f).isLt⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    rw [sum_eq]
    exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply j)
  right_inv f := by
    funext i
    apply Fin.ext
    dsimp only
    rw [sum_eq]
    exact congrArg (fun z => (z i).val) (finFunctionFinEquiv.symm_apply_apply f)

theorem digits_eq : digits r m = finFunctionFinEquiv.symm := by ext; rfl

structure Axes (I : Type) where
  size : ℕ
  enum : Fin size ≃ I

namespace Axes

def fin (m : ℕ) : Axes (Fin m) := ⟨m,Equiv.refl _⟩

def combine {J : Type} (a : Axes I) (b : Axes J) : Axes (I ⊕ J) :=
  ⟨a.size+b.size,finSumFinEquiv.symm.trans (Equiv.sumCongr a.enum b.enum)⟩

def pair (a : Axes I) : Axes (I × I) :=
  ⟨a.size*a.size,finProdFinEquiv.symm.trans (Equiv.prodCongr a.enum a.enum)⟩

def powers (a : Axes I) (r : ℕ) : Axes (I → Fin r) :=
  ⟨r^a.size,(digits r a.size).trans (Equiv.arrowCongr a.enum (Equiv.refl _))⟩

def signs (a : Axes I) : Axes (I → Bool) :=
  ⟨2^a.size,(digits 2 a.size).trans (Equiv.arrowCongr a.enum finTwoEquiv)⟩

def places (a : Axes I) : Axes (Clear.Places I) := (a.powers 3).combine a.pair

def keys (a : Axes I) : Axes (Laurent.Key I) :=
  (Axes.mk 2 finTwoEquiv).combine (a.combine a.pair)

def choices (g : Laurent.Gates) : Axes (Laurent.Choice g) :=
  ⟨4^g.length,digits 4 g.length⟩

theorem signs_digit (a : Axes I) (j : Fin (2^a.size)) (i : I) :
    a.signs.enum j i = (j.val / 2^(a.enum.symm i).val % 2 == 1) := rfl

theorem powers_digit (a : Axes I) (j : Fin (r^a.size)) (i : I) :
    ((a.powers r).enum j i).val = j.val / r^(a.enum.symm i).val % r := rfl

theorem choices_digit (g : Laurent.Gates) (j : Fin (4^g.length)) (i : Laurent.Row g) :
    ((choices g).enum j i).val = j.val / 4^i.val % 4 := rfl

def loop [Field K] (a : Axes I) (prod : Bool) (f : I → Code K) : Code K :=
  .loop prod a.size fun i => f (a.enum i)

variable [Fintype I]

theorem card (a : Axes I) : Fintype.card I = a.size :=
  (Fintype.card_congr a.enum.symm).trans (Fintype.card_fin _)

def register (a : Axes I) : Enumeration I := (finCongr a.card).trans a.enum

theorem register_fin (m : ℕ) :
    (fin m).register = finCongr (Fintype.card_fin _) := by ext; rfl

theorem register_choices (g : Laurent.Gates) :
    (choices g).register = LaurentReader.choices g := by ext; rfl

theorem register_keys (a : Axes I) : a.keys.register = LaurentReader.keys a.register := by
  rcases a with ⟨n,e⟩
  have h : Fintype.card I=n := (Axes.mk n e).card
  subst n
  rfl

variable [DecidableEq I]

theorem register_signs (a : Axes I) : a.signs.register = Enumeration.signs a.register := by
  rcases a with ⟨n,e⟩
  have h : Fintype.card I=n := (Axes.mk n e).card
  subst n
  apply Equiv.ext
  intro i
  rfl

theorem register_places (a : Axes I) : a.places.register = Enumeration.places a.register := by
  rcases a with ⟨n,e⟩
  have h : Fintype.card I=n := (Axes.mk n e).card
  subst n
  apply Equiv.ext
  intro i
  rfl

variable [Field K] [Fintype K] [DecidableEq K]
omit [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem code_loop (a : Axes I) (prod : Bool) (f : I → Code K) :
    Code.loop prod (Fintype.card I) (fun i => f (a.register i)) = a.loop prod f := by
  rcases a with ⟨n,e⟩
  have h : Fintype.card I=n := (Axes.mk n e).card
  subst n
  rfl

omit [DecidableEq I] in
theorem code_prod (a : Axes I) (f : I → Word K n d) (h : Fintype.card I≤Fintype.card K) :
    (Word.prod a.register h f).code = a.loop true (fun i => (f i).code) :=
  a.code_loop true (fun i => (f i).code)

omit [DecidableEq I] in
theorem code_sum (a : Axes I) (f : I → Word K n d) (h : Fintype.card I≤Fintype.card K) :
    (Word.sum a.register h f).code = a.loop false (fun i => (f i).code) :=
  a.code_loop false (fun i => (f i).code)

end Axes
end ECDLP.Tate.Schedule.Exec
