import Review.formal.PostOrdinalLabels

/-!
# A rectangular transition table

Row q, column a is either a halt or a next state with one instruction.
The numbering preserves each individual step, including its head
displacement. The input and output words use the same alphabet.
-/
namespace ECDLP.Post.Ordinal
set_option autoImplicit false
open Turing

abbrev Entry (m n : ℕ) := Option (State n × TM0.Stmt (Letter m))
abbrev Table (m n : ℕ) := Vector (Vector (Entry m n) (m+4)) (n+1)

variable {m n : ℕ}

def machine (A : Table m n) : TM0.Machine (Letter m) (State n) :=
  fun q a => A[q.val][a.val]

def rows (M : TM0.Machine (Letter m) (State n)) : Table m n :=
  Vector.ofFn fun q => Vector.ofFn (M q)

theorem machine_rows (M : TM0.Machine (Letter m) (State n)) : machine (rows M) = M := by
  funext q a
  simp only [machine,rows,Vector.getElem_ofFn]

section relabel
variable {Γ Γ' Λ Λ' : Type} [Inhabited Γ] [Inhabited Γ'] [Inhabited Λ] [Inhabited Λ']
variable {M : TM0.Machine Γ Λ}
variable (f : PointedMap Γ Γ') (g : PointedMap Γ' Γ)
variable (u : PointedMap Λ Λ') (v : Λ' → Λ)
variable (fg : ∀ a, g (f a) = a) (uv : ∀ q, v (u q) = q)
include fg uv

private theorem map_edge {i j : ℕ} {x y : TM0.Cfg Γ Λ} (h : Edge M i x j y) :
    Edge (M.map f g u v) i (x.map f u) j (y.map f u) := by
  cases h with
  | left h =>
    simp only [TM0.Cfg.map,Tape.map_move]
    apply Edge.left
    simp only [TM0.Machine.map,Tape.map_fst,fg,uv,h,Option.map_some]
    rfl
  | right h =>
    simp only [TM0.Cfg.map,Tape.map_move]
    apply Edge.right
    simp only [TM0.Machine.map,Tape.map_fst,fg,uv,h,Option.map_some]
    rfl
  | write h =>
    simp only [TM0.Cfg.map,Tape.map_write]
    apply Edge.write
    simp only [TM0.Machine.map,Tape.map_fst,fg,uv,h,Option.map_some]
    rfl

private theorem map_path {i j S t : ℕ} {x y : TM0.Cfg Γ Λ} (p : Path M S i x j y t) :
    Path (M.map f g u v) S i (x.map f u) j (y.map f u) t := by
  induction p with
  | done h => exact .done h
  | step h e _ ih => exact .step h (map_edge f g u v fg uv e) ih

theorem map_run {x y : List Γ} {t S : ℕ} (r : Executes M x y t S) :
    Executes (M.map f g u v) (x.map f) (y.map f) t S := by
  obtain ⟨hx,hy,q,p,h⟩ := r
  have path := map_path f g u v fg uv p
  have halt := M.map_step f g u v (S:=Set.univ) fg (fun q _ => uv q) ⟨q,Tape.mk₁ y⟩ trivial
  rw [TM0.map_init] at path
  rw [h,Option.map_none] at halt
  simp only [TM0.Cfg.map,Tape.map_mk₁] at path halt
  exact ⟨by simpa using hx,by simpa using hy,u q,path,halt.symm⟩

end relabel

theorem tabulate (B : Binary) :
    ∃ (m n : ℕ) (A : Table m n), ∀ {x y : List Bool} {t S : ℕ},
      B.Runs x y t S → Executes (machine A) (word m x) (word m y) t S := by
  obtain ⟨m,e,z,p,b⟩ := letters B
  obtain ⟨n,r,h⟩ := states B
  let f : PointedMap B.Γ (Letter m) := ⟨e,z⟩
  let g : PointedMap (Letter m) B.Γ :=
    ⟨e.symm,(congrArg e.symm z.symm).trans (e.symm_apply_apply _)⟩
  let u : PointedMap B.Λ (State n) := ⟨r,h⟩
  let M := B.M.map f g u r.symm
  have chars (x : List Bool) : (B.code x).map f = word m x := by
    simp only [Binary.code,word,List.map_cons,List.map_map]
    rw [show f B.boundary = boundary m from p,
        show f ∘ B.digit = digit m from funext b]
  refine ⟨m,n,rows M,?_⟩
  intro x y t S run
  rw [machine_rows,←chars,←chars]
  exact map_run f g u r.symm e.symm_apply_apply r.symm_apply_apply run

#print axioms tabulate

end ECDLP.Post.Ordinal
