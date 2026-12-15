import Review.formal.RAMList

/-!
# Uniform lookup and tabulation with an explicit space proof

The tabulator builds a right-associated table from the end. It invokes
the same program for every entry and materializes only when the length
is polynomial. The final lookup requires only the table and the index.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}

variable {n : ι → ℕ}

def tab (h : NatE e n) : Env (Rows n) :=
  (e.pull row).push (fun j => .n (col j)) ((col_bits h).add (Bound.lit _ 1))

theorem tab_over (h : NatE e n) : Over e (tab h) row :=
  ⟨rfl,(Build.arg (tab h)).fst⟩

theorem tab_index (h : NatE e n) : NatE (tab h) col :=
  (Build.arg (tab h)).snd

def tabMap {d : Env κ} {r : κ → ι} {k : κ → ℕ}
    (_w : Over e d r) (_a : NatE d k) (p : ∀ j, k j < n (r j)) :
    κ → Rows n := fun j => ⟨r j,k j,p j⟩

theorem tab_lift (h : NatE e n) {d : Env κ} {r : κ → ι} {k : κ → ℕ}
    (w : Over e d r) (a : NatE d k) (p : ∀ j, k j < n (r j)) :
    Over (tab h) d (tabMap w a p) :=
  ⟨w.scale,w.arg.pair a⟩

theorem table_size {t m : ℕ} {f : Fin t → Data} (h : ∀ j, (f j).size ≤ m) :
    (table f).size ≤ t*(m+1)+2 := by
  have a : ∀ x ∈ List.ofFn f, x.size ≤ m := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h i
  simpa only [table,List.length_ofFn] using pack_bound a

variable {F : ∀ i, Fin (n i) → Data}

theorem poly_table (p : Poly e.s n)
    (b : Poly (scaleAt e.s (row (n:=n))) (fun j => (F j.1 j.2).size)) :
    Poly e.s (fun i => (table (F i)).size) := by
  obtain ⟨k,q⟩ := b
  have f : Poly e.s (fun i => (e.s.poly.size i)^k) := ⟨k,fun _ => le_rfl⟩
  exact ((p.mul (f.add (Bound.lit _ 1))).add (Bound.lit _ 2)).down
    (fun i => table_size (fun j => q ⟨i,j⟩))

theorem Build.lookup (h : Build e (fun i => table (F i))) (a : ∀ i, Fin (n i))
    (idx : NatE e (fun i => (a i).val)) :
    Build e (fun i => F i (a i)) := by
  have b : ListE e (fun i => List.ofFn (F i)) := h
  have t := b.get idx (fun i => by rw [List.length_ofFn]; exact (a i).isLt)
  exact t.congr fun i => by simp only [List.getElem_ofFn]

theorem Build.tabulate (h : NatE e n) (p : Poly e.s n) (F : ∀ i, Fin (n i) → Data)
    (b : Build (tab h) (fun j => F j.1 j.2)) :
    Build e (fun i => table (F i)) := by
  let x := fun i k => pack ((List.ofFn (F i)).drop (n i - k))
  have room : ShortStates e n x :=
    (poly_pull (poly_table p b.size) row).down (fun _ => pack_drop _ _)
  have seed : Build e (fun i => x i 0) := by
    apply (ListE.nil e).congr
    intro i
    simp only [x,Nat.sub_zero,List.drop_eq_nil_of_le (by rw [List.length_ofFn] :
      (List.ofFn (F i)).length ≤ n i)]
  have step : Build (visit h room) (fun j => x (row j) (col j+1)) := by
    let w := visit_over h room
    have a : NatE (visit h room) (fun j => n (row j)-(col j+1)) :=
      NatE.sub (h.lift w) ((visit_index h room).add (NatE.lit _ 1))
    have q (j : Rows n) : n (row j)-(col j+1)<n (row j) := by
      have := col_lt j
      omega
    have t := b.lift (tab_lift h w a q)
    apply (t.pair (visit_state h room)).congr
    intro j
    have d : n (row j)-(col j+1)<(List.ofFn (F (row j))).length := by
      rw [List.length_ofFn]
      exact q j
    have s : n (row j)-(col j+1)+1=n (row j)-col j := by have := col_lt j; omega
    unfold x
    rw [List.drop_eq_getElem_cons d,List.getElem_ofFn,s,pack_cons]
    rfl
  exact (Build.fold h p.time x seed room step).congr fun i => by simp [x,table]

end ECDLP.RAM

