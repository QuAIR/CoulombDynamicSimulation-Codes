module

public import CoulombDynamics.Uniform.Stream.Cursor

/-!
# Exact price and correctness of a complete traversal

Every subtree incurs one entry and one exit in addition to one
dispatch per instruction. The initial cursor already occupies the
root. The accounting includes zero-length leaves and zero-trip loops.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream.Cursor

variable {α : Type} {b d i n r v : ℕ} {s t : Stream α} {f : Fin n → Stream α}

/-- Price including the entry dispatch from the parent. -/
def bill (s : Stream α) := 2*s.visits + s.emit.length

theorem bill_pos (s : Stream α) : 0 < bill s := by
  have := visits_pos s
  unfold bill
  omega

theorem bill_append (s t : Stream α) :
    bill (s.append t) = bill s + bill t + 2 := by
  rw [bill,bill,bill,visits,emit_append,List.length_append]
  omega

theorem bill_loop (f : Fin n → Stream α) :
    bill (loop n f) = ((List.finRange n).map (fun i => bill (f i))).sum + 2 := by
  rw [← List.ofFn_eq_map,List.sum_ofFn,bill,visits,emit_loop,List.length_flatMap,
    ← List.ofFn_eq_map,List.sum_ofFn]
  simp only [bill,Finset.sum_add_distrib,← Finset.mul_sum]
  omega

def Complete (s : Stream α) (b d : ℕ) :=
  Journey s b d [0] [] (bill s-1) s.emit

theorem Complete.child (a : Complete t b d) (hc : Child s i t) (hi : i < b) :
    Journey s b (d+1) [i] [i+1] (bill t) t.emit := by
  have h := Journey.enter a hc hi
  rwa [Nat.sub_add_cancel (bill_pos t)] at h

theorem local_tail (p : List α) (hp : p.length ≤ b) (i : ℕ) (hi : i ≤ p.length) :
    Journey (leaf p) b (d+1) [i] [] (p.length-i+1) (p.drop i) := by
  by_cases h : i < p.length
  · rw [List.drop_eq_getElem_cons h,show p.length-i+1 = p.length-(i+1)+1+1 by omega]
    refine Journey.move (o:=some p[i]) (by simp) (singleton (hi.trans hp) (Nat.succ_pos d))
      ?_ (local_tail p hp (i+1) h)
    rw [step,List.getElem?_eq_getElem h]
  obtain rfl := hi.antisymm (Nat.le_of_not_gt h)
  rw [List.drop_length,Nat.sub_self]
  refine Journey.single (o:=none) (by simp) (singleton hp (Nat.succ_pos _)) ?_ safe_nil
  rw [step,List.getElem?_eq_none le_rfl]
termination_by p.length-i

theorem local_burst (p : List α) (hp : p.length ≤ b) :
    Complete (leaf p) b (d+1) := by
  unfold Complete
  rw [emit_leaf,show bill (leaf p)-1 = p.length-0+1 by rw [bill,emit_leaf,visits]; omega]
  simpa using local_tail (d:=d) p hp 0 (Nat.zero_le _)

theorem pair (a : Complete s b d) (c : Complete t b d) (hb : 2 ≤ b) :
    Complete (s.append t) b (d+1) := by
  have h := (a.child (left s t) (by omega)).append (c.child (right s t) hb)
  have e : step (s.append t) [2] = (none,[]) := by simp [step]
  have ht := h.append (Journey.single (by simp) (singleton hb (Nat.succ_pos d)) e safe_nil)
  unfold Complete
  rw [bill_append,show bill s+bill t+2-1 = bill s+bill t+1 by omega]
  simpa only [emit_append,Option.toList_none,List.append_nil] using ht

theorem subsequence (hf : ∀ j, Complete (f j) b d) (hb : n ≤ b)
    (l : List (Fin n)) (a : ℕ) (ha : a ≤ n)
    (hl : ∀ j : Fin l.length, (l.get j).val = a+j.val) :
    Journey (loop n f) b (d+1) [a] [a+l.length]
      (l.map (fun i => bill (f i))).sum (l.flatMap (fun i => (f i).emit)) := by
  induction l generalizing a with
  | nil => exact Journey.stop (singleton (ha.trans hb) (Nat.succ_pos _))
  | cons i l ih =>
    have hi : i.val = a := hl ⟨0,Nat.succ_pos _⟩
    subst a
    have h : ∀ j : Fin l.length, (l.get j).val = i.val+1+j.val := by
      intro j
      have h' := hl j.succ
      rw [List.get_cons_succ',Fin.val_succ] at h'
      omega
    rw [List.length_cons,List.map_cons,List.sum_cons,List.flatMap_cons,
        show i.val+(l.length+1) = i.val+1+l.length by omega]
    exact ((hf i).child (get f i) (i.isLt.trans_le hb)).append (ih _ i.isLt h)

theorem loop_all (hf : ∀ j, Complete (f j) b d) (hb : n ≤ b) :
    Complete (loop n f) b (d+1) := by
  have h := subsequence hf hb (List.finRange n) 0 (Nat.zero_le _) (by intros; simp)
  rw [List.length_finRange,Nat.zero_add] at h
  have e : step (loop n f) [n] = (none,[]) := by simp [step]
  have ht := h.append (Journey.single (by simp) (singleton hb (Nat.succ_pos d)) e safe_nil)
  unfold Complete
  rw [bill_loop,show ∀ x : ℕ, x+2-1=x+1 by omega]
  simpa only [emit_loop,Option.toList_none,List.append_nil] using ht

theorem complete (hs : Bound s r d v) (hr : r ≤ b) (hv : v ≤ b) (hb : 2 ≤ b) :
    Complete s b (d+1) := by
  induction s generalizing d with
  | leaf p => exact local_burst p ((show p.length ≤ r from hs.fits).trans hr)
  | append s t ih₁ ih₂ =>
    obtain ⟨hf,hv'⟩ := hs
    rw [Fits] at hf
    rw [visits] at hv'
    cases d with
    | zero => omega
    | succ d => exact pair (ih₁ ⟨hf.2.1,by omega⟩) (ih₂ ⟨hf.2.2,by omega⟩) hb
  | loop n f ih =>
    have hn := hs.cursor
    obtain ⟨hf,hv'⟩ := hs
    rw [Fits] at hf
    rw [visits] at hv'
    cases d with
    | zero => omega
    | succ d =>
      refine loop_all (fun i => ih i ⟨hf.2 i,?_⟩) (by omega)
      have := Finset.single_le_sum (f:=fun i => (f i).visits)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega

end CoulombDynamics.Uniform.Stream.Cursor
