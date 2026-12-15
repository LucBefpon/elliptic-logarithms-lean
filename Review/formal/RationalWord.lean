import Review.formal.RationalBasis

/-!
# Evaluating the selected Fourier word with rational pairs
Only scalar rotations occur in the selected word. The returned list
contains one reciprocal pivot per rotation in chronological order.
-/
namespace ECDLP.Gauss.QPacket
set_option autoImplicit false
open ECDLP.Numerics DLog.RationalInput DLog.Exponentials DLog.Precision
open Matrix Complex ECDLP.Gauss.Metric
open scoped Matrix Real

variable {d : ℕ} (p : QPacket (Fin d))
abbrev Word (d : ℕ) := List (Move (Fin d))

def run (p : QPacket (Fin d)) : Word d → List Pair × QPacket (Fin d)
  | [] => ([],p)
  | .one i :: l =>
    let w := ((p.turn i).cache.run l)
    (recip (p.H i i)::w.1,w.2)
  | .shear K _ :: l => (p.slide K).cache.run l
  | .all :: l => p.run l

variable {l k : Word d}

theorem run_eq (hs : p.val.Valid) (ok : ∀ m ∈ l, m ≠ .all) :
    (p.run l).2.val = (p.val.transform l).2 ∧
    ((p.run l).1.map (fun z => (value z)^(2⁻¹:ℂ))).prod = (p.val.transform l).1 ∧
    (∀ z ∈ (p.run l).1, 0 < (value z).re) ∧ (p.run l).1.length ≤ l.length := by
  induction l generalizing p with
  | nil => simp [run,Packet.transform]
  | cons m l ih =>
    have tail (m') (h : m' ∈ l) := ok m' (List.mem_cons_of_mem _ h)
    cases m with
    | all => exact False.elim (ok _ (List.mem_cons_self ..) rfl)
    | one i =>
      have v : (p.turn i).val.Valid := by rw [val_turn];exact hs.flip i
      obtain ⟨a,b,c,e⟩ := ih (p.turn i) v tail
      rw [val_turn] at a b
      simp only [run,cache_eq,Packet.transform,Packet.perform,Packet.bond,List.map_cons,
        List.prod_cons,root_eq _ _ hs,List.length_cons]
      exact ⟨a,congrArg _ b,List.forall_mem_cons.mpr ⟨p.root_pos i hs,c⟩,Nat.succ_le_succ e⟩
    | shear K h =>
      have v : (p.slide K).val.Valid := by rw [val_slide];exact hs.twist h
      obtain ⟨a,b,c,e⟩ := ih (p.slide K) v tail
      rw [val_slide] at a b
      simp only [run,cache_eq,Packet.transform,Packet.perform,Packet.bond,one_mul,List.length_cons]
      exact ⟨a,b,c,e.trans (Nat.le_succ _)⟩

theorem append (l k : Word d) :
    p.run (l++k) =
      ((p.run l).1 ++ ((p.run l).2.run k).1,((p.run l).2.run k).2) := by
  induction l generalizing p with
  | nil => simp [run]
  | cons m l ih =>
    cases m <;> simp only [List.cons_append,run,ih]

theorem source (l : Word d) (z : Pair) (hz : z ∈ (p.run l).1) :
    ∃ k : Word d, k <+: l ∧ ∃ i, z = recip ((p.run k).2.H i i) := by
  induction l generalizing p with
  | nil => simp [run] at hz
  | cons m l ih =>
    have go (q : QPacket (Fin d)) (h : z ∈ (q.run l).1) (eq : ∀ k, (p.run (m::k)).2 = (q.run k).2) :
        ∃ k : Word d, k <+: m :: l ∧ ∃ i, z = recip ((p.run k).2.H i i) := by
      obtain ⟨k,hk,i,e⟩ := ih q h
      obtain ⟨w,hw⟩ := hk
      exact ⟨m::k,⟨w,by rw [List.cons_append,hw]⟩,i,by rw [eq];exact e⟩
    cases m with
    | all => exact go p hz (fun _ => rfl)
    | shear K h => exact go (p.slide K).cache hz (fun _ => rfl)
    | one i =>
      rw [run,List.mem_cons] at hz
      rcases hz with e|h
      · exact ⟨[],List.nil_prefix,i,e⟩
      · exact go (p.turn i).cache h (fun _ => rfl)

def finish (F : Frame (Fin d)) (l : Word d) :=
  let r := p.run l
  (foldRoot r.1,r.2.changeBasis (F.eval l).pᵀ)

theorem finish_eq (hs : p.val.Valid) (ok : ∀ m ∈ l, m ≠ .all)
    {F : Frame (Fin d)} (hu : IsUnit (F.walk l).p.det) :
    (p.finish F l).2.val = p.val.result F l ∧
    ∀ t : ℕ, ‖value (approxRoot (p.finish F l).1 t) - (p.val.transform l).1‖ ≤ eps t := by
  obtain ⟨a,b,c,_⟩ := p.run_eq hs ok
  have ut : IsUnit (F.walk l).pᵀ.det := by rw [det_transpose];exact hu
  simp only [finish,Frame.eval_eq,val_basis _ _ ut,a,Packet.result,true_and]
  intro t
  rw [←b]
  exact approximate_product _ c t

end ECDLP.Gauss.QPacket
