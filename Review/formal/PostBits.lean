import Review.formal.PostClock
import Review.formal.PostBinary
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A fixed number of bits per position, including head and state
A deliberately redundant binary representation suffices. Each position
has a one-hot code for the triple (symbol, head flag, current state).
No tape data or coordinate is stored outside this representation.
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
variable {Γ Λ : Type} [Inhabited Γ]
variable {S : ℕ}
variable {p q : View Γ Λ}

abbrev Token (Γ Λ : Type) := Γ × Bool × Λ

def token (p : View Γ Λ) (i : ℕ) : Token Γ Λ :=
  (p.2.Tape.nth (i-p.1),decide ((i:ℤ)=p.1),p.2.q)

theorem read_state (p : View Γ Λ) (i : ℕ) : (token p i).2.2 = p.2.q := rfl

theorem read_head (p : View Γ Λ) (i : ℕ) : (token p i).2.1=true ↔ (i:ℤ)=p.1 :=
  decide_eq_true_iff

theorem tape_eq {U V : Tape Γ} (h : ∀ z, U.nth z=V.nth z) : U=V := by
  have a : U.head=V.head := h 0
  have b : U.left=V.left := ListBlank.ext fun n => h (.negSucc n)
  have c : U.right=V.right := ListBlank.ext fun n => h (.ofNat (n+1))
  cases U
  cases V
  congr

theorem tokens_unique (a : Inside S p) (b : Inside S q)
    (h : ∀ i ≤ S, token p i=token q i) : p=q := by
  have f := a.1
  have g := a.2.1
  have eq : p.1=q.1 := by
    have hp := (read_head p p.1.toNat).mpr (Int.toNat_of_nonneg f)
    rw [h _ (by omega),read_head] at hp
    exact (Int.toNat_of_nonneg f).symm.trans hp
  have state : p.2.q=q.2.q := congrArg (fun t => t.2.2) (h 0 (Nat.zero_le _))
  have data : p.2.Tape=q.2.Tape := by
    apply tape_eq
    intro z
    by_cases u : p.1+z < 0 ∨ (S:ℤ) < p.1+z
    · exact (a.2.2 z u).trans (b.2.2 z (by omega)).symm
    have t : p.2.Tape.nth (((p.1+z).toNat:ℤ)-p.1) =
        q.2.Tape.nth (((p.1+z).toNat:ℤ)-q.1) :=
      congrArg Prod.fst (h (p.1+z).toNat (by omega))
    rwa [Int.toNat_of_nonneg (show 0 ≤ p.1+z by omega),
      show p.1+z-p.1=z by omega,show p.1+z-q.1=z by omega] at t
  rcases p with ⟨u,⟨s,t⟩⟩
  rcases q with ⟨v,⟨r,w⟩⟩
  simp only at eq state data
  rw [eq,state,data]

abbrev Slots (Γ Λ : Type) (S : ℕ) := Fin (S+1) × Token Γ Λ

noncomputable def store (S : ℕ) (p : View Γ Λ) (j : Slots Γ Λ S) : Bool := by
  classical
  exact decide (token p j.1 = j.2)

theorem store_inj (a : Inside S p) (b : Inside S q) (h : store S p=store S q) : p=q := by
  apply tokens_unique a b
  intro i hi
  have z := congrFun h (⟨i,Nat.lt_succ_of_le hi⟩,token p i)
  simpa [store,eq_comm] using z

theorem slots (Γ Λ : Type) [Finite Γ] [Finite Λ] (S : ℕ) :
    Nat.card (Slots Γ Λ S) = (S+1)*Nat.card (Token Γ Λ) := by
  rw [Slots,Nat.card_prod,Nat.card_fin]


end ECDLP.Post

