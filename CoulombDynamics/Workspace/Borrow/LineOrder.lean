module

public import CoulombDynamics.Workspace.Borrow.Scheduled

/-!
# Pairing input as a line order

The input is one table of n distinct labels. Entries 2j and 2j+1
are the two endpoints of the j-th prescribed pair. Entries after
2k are the remaining labels in any order. Only forward reads are
used. The fully alternating branch requires no table at all.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing

open Execution Model CoulombDynamics.FinalTime

variable {n k : ℕ} {D A : Type}

structure LineOrder (e : Pairing n k) where
  labels : Fin n ↪ Fin n
  endpoints : ∀ i, labels (front (pairing_bound e) i) = e i

variable {e : Pairing n k}

theorem prefix_slot (hk : 2*k ≤ n) (i : Fin n) (hi : i.val < 2*k) :
    ∃ x, front hk x = i := by
  let j : Fin k := ⟨i.val/2,by omega⟩
  rcases Nat.mod_two_eq_zero_or_one i.val with h|h
  · refine ⟨(j,false),Fin.ext ?_⟩
    simp [front,pairs,j]
    omega
  refine ⟨(j,true),Fin.ext ?_⟩
  simp [front,pairs,j]
  omega

theorem LineOrder.read_eq (x : LineOrder e) : read (pairing_bound e) x.labels = e :=
  Function.Embedding.ext x.endpoints

theorem LineOrder.cover (e : Pairing n k) : Nonempty (LineOrder e) := by
  refine ⟨order e,?_⟩
  intro i
  exact congrArg (fun f : Pairing n k => f i) (covers e)

theorem LineOrder.classify (x : LineOrder e) (j : Fin n) :
    x.labels j ∈ Set.range e ↔ j.val < 2*k := by
  constructor
  · rintro ⟨i,hi⟩
    have h := x.labels.injective ((x.endpoints i).trans hi)
    rw [← h]
    exact front_lt _ _
  intro h
  obtain ⟨i,rfl⟩ := prefix_slot (pairing_bound e) j h
  exact ⟨i,(x.endpoints i).symm⟩

theorem LineOrder.remaining (x : LineOrder e) (j : Fin n) (hj : j ∉ Set.range e) :
    ∃! i, 2*k ≤ i.val ∧ x.labels i = j := by
  obtain ⟨i,rfl⟩ := (Finite.injective_iff_bijective.mp x.labels.injective).2 j
  refine ⟨i,⟨Nat.le_of_not_gt (mt (x.classify i).mpr hj),rfl⟩,?_⟩
  exact fun t h => x.labels.injective h.2

def complete (n : ℕ) : Pairing n (n/2) := donors n (n/2) (by omega)

theorem complete_eq (n : ℕ) : complete n = front (by omega) := by
  apply Function.Embedding.ext
  intro i
  simp [complete,donors,pairs,front]

theorem rank_complete (i : Fin n) : rank (complete n) i = i := by
  by_cases h : i.val < 2*(n/2)
  · obtain ⟨x,hx⟩ := prefix_slot (pairing_bound (complete n)) i h
    have h' : complete n x = i := by rwa [complete_eq]
    rw [← h']
    apply Fin.ext
    change ordinal (complete n) (complete n x) = _
    rw [ordinal_on,complete_eq]
  have hi : i ∉ Set.range (complete n) := by
    rintro ⟨x,hx⟩
    rw [complete_eq] at hx
    exact h (hx ▸ front_lt _ x)
  have hh := ordinal_lt (complete n) i
  apply Fin.ext
  change ordinal (complete n) i = i.val
  rw [ordinal_off _ hi] at hh ⊢
  omega

theorem order_complete (n : ℕ) : order (complete n) = Function.Embedding.refl _ := by
  apply Function.Embedding.ext
  intro i
  change order (complete n) i = i
  simpa only [rank_complete] using order_rank (complete n) i

theorem roll_complete (i : Fin n) : roll n (n/2) i = i := by
  apply Fin.ext
  simp [roll]

theorem wire_complete (v : Wires n D A) : wire (n/2) (order (complete n)) v = v := by
  rw [order_complete]
  rcases v with ⟨i,d⟩|a
  · rw [wire,roll_complete]; rfl
  rfl

theorem gate_complete (u : Gate (Wires n D A)) :
    mapGate (n/2) (order (complete n)) u = u := by
  have he : (number D A (rename (n/2) (order (complete n)))).toEmbedding =
      Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro i
    exact (wire_number (n/2) (order (complete n)) i).trans (wire_complete i)
  rw [mapGate,he]
  rfl

theorem program_complete (p : Program (Wires n D A)) :
    mapProgram (n/2) (order (complete n)) p = p := by
  rw [mapProgram,show mapGate (D:=D) (A:=A) (n/2) (order (complete n)) = id from
    funext gate_complete,List.map_id]

end CoulombDynamics.Workspace.Borrow.Listing
