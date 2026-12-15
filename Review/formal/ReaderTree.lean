import Review.formal.ProblemStatement

/-!
# Prefix cancellation for the independent grammar

The check uses only the public statement. In particular neither the
program representation nor a tape parser is used in this argument.
-/
namespace EllipticLogarithm.Reader
set_option autoImplicit false

inductive Tree where
  | atom (n : ℕ)
  | join (x y : Tree)

open _root_.EllipticLogarithm.Reader.Tree

def wire : Tree → List Bool
  | atom n => nat n
  | join x y => pair (wire x) (wire y)

private def number : List Bool → ℕ
  | [] => 0
  | b :: x => Nat.bit b (number x)

private theorem recover (n : ℕ) : number n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rw [Nat.zero_bits,number]
  | bit b x nz ih => rw [Nat.bits_append_bit x b nz,number,ih]

private def body (w s : List Bool) :=
  w.flatMap (fun b => [true,b]) ++ false :: s

private theorem body_cut {w v s t : List Bool} (h : body w s = body v t) :
    w = v ∧ s = t := by
  induction w generalizing v with
  | nil =>
    cases v <;> simp [body] at h
    exact ⟨rfl,h⟩
  | cons b l ih =>
    cases v with
    | nil => simp [body] at h
    | cons c r =>
      have p : b = c ∧ body l s = body r t := by
        simpa [body] using h
      obtain ⟨rfl,rfl⟩ := ih p.2
      exact ⟨by rw [p.1],rfl⟩

theorem nat_cut {m n : ℕ} {s t : List Bool} (h : nat m ++ s = nat n ++ t) :
    m = n ∧ s = t := by
  have e : body m.bits s = body n.bits t := by simpa [nat,body] using h
  obtain ⟨a,b⟩ := body_cut e
  exact ⟨by simpa only [recover] using congrArg number a,b⟩

theorem wire_cut {x y : Tree} {s t : List Bool} (h : wire x ++ s = wire y ++ t) :
    x = y ∧ s = t := by
  induction x generalizing y s t with
  | atom n =>
    cases y with
    | atom m =>
      obtain ⟨rfl,rfl⟩ := nat_cut (m:=n) (n:=m) h
      exact ⟨rfl,rfl⟩
    | join => simp [wire,nat,pair] at h
  | join a b ia ib =>
    cases y with
    | atom => simp [wire,nat,pair] at h
    | join c d =>
      have e : wire a ++ (wire b ++ s) = wire c ++ (wire d ++ t) := by
        simpa only [wire,pair,List.cons_append,List.cons.injEq,true_and,List.append_assoc] using h
      obtain ⟨rfl,f⟩ := ia e
      obtain ⟨rfl,rfl⟩ := ib f
      exact ⟨rfl,rfl⟩

theorem reply_prefix {m n i j : ℕ} {s t : List Bool}
    (h : pair (nat m) (nat n) ++ s = pair (nat i) (nat j) ++ t) :
    m = i ∧ n = j ∧ s = t := by
  have w := wire_cut (x:=join (atom m) (atom n)) (y:=join (atom i) (atom j)) h
  simpa only [join.injEq,atom.injEq,and_assoc] using w

#print axioms reply_prefix
end EllipticLogarithm.Reader
