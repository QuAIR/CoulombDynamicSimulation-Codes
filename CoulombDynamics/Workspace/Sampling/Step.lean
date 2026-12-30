module

public import CoulombDynamics.Workspace.Sampling.Hit
public import CoulombDynamics.Workspace.Sampling.Reject

/-!
# Padded time selector on the physical coin wires
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Sampling

open Execution Leaf Network

open Grid

variable {p b c : ℕ}

def search (p b c : ℕ) (i : Fin (p+1)) : List (Fin (p+1)) → Network (CoinWires p b c) (Fin b)
  | [] => constant _ 0
  | j::l => chooseWord (hit p b c i j) (slot p b c j) (search p b c i l)

theorem run_search (i : Fin (p+1)) (l : List (Fin (p+1))) (x : Bits (CoinWires p b c))
    (h : ∀ v, (Grid.times (coinEquiv p b c x))[i.val]? = some v →
      ∃ j ∈ l, ((coinEquiv p b c x).2.1 j).val = v) :
    (search p b c i l).run x = digits b (((Grid.times (coinEquiv p b c x))[i.val]?).getD 0) := by
  induction l with
  | nil =>
    cases he : (Grid.times (coinEquiv p b c x))[i.val]? with
    | none => simp [search]
    | some v => simpa using h _ he
  | cons j l ih =>
    simp only [search,run_chooseWord,run_hit]
    split
    · next he => rw [he, Option.getD_some, ← read_slot, digits_value]
    · next he =>
      apply ih
      intro v hv
      obtain ⟨t,ht,ht'⟩ := h v hv
      rcases List.mem_cons.mp ht with rfl|ht
      · exact False.elim (he (by rw [ht']; exact hv))
      exact ⟨t, ht, ht'⟩

def step (p b c : ℕ) (i : Fin (p+1)) : Network (CoinWires p b c) (Unit ⊕ Fin b) :=
  (active Sum.inl i).fork (search p b c i (List.ofFn id))

theorem run_step (p b c : ℕ) (i : Fin (p+1)) (x : Bits (CoinWires p b c)) :
    (step p b c i).run x =
      let u := coinEquiv p b c x
      Sum.elim (fun _ => if i.val < (Grid.times u).length then 1 else 0)
        (digits b (((Grid.times u)[i.val]?).getD 0)) := by
  have hu : x ∘ Sum.inl = (coinEquiv p b c x).1 := rfl
  simp only [step,run_fork,Grid.times_length,← hu]
  congr 1
  · funext j
    exact run_active _ _ _
  · apply run_search
    intro v hv
    have hv' := List.mem_of_getElem? hv
    rw [Grid.times,(Grid.sort_perm _).mem_iff] at hv'
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hv')
    exact ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,hj⟩

def rowCost (p b : ℕ) := 2*aboveCost p b+12+b+b^2+22*b+1

theorem size_search (p b c : ℕ) (i : Fin (p+1)) (l : List (Fin (p+1))) :
    (search p b c i l).size ≤ b+l.length * rowCost p b := by
  induction l with
  | nil => simp [search]
  | cons j l ih =>
    rw [search,List.length_cons,Nat.succ_mul]
    refine (size_chooseWord _ _ _).trans ?_
    rw [size_slot]
    have := size_hit p b c i j
    unfold rowCost at *
    omega

def stepCost (p b : ℕ) := 8*(p+1)+(b+(p+1) * rowCost p b)

theorem size_step (p b c : ℕ) (i : Fin (p+1)) : (step p b c i).size ≤ stepCost p b := by
  rw [step,size_fork,stepCost]
  refine Nat.add_le_add (size_active _ _) ?_
  simpa only [List.length_ofFn] using size_search p b c i (List.ofFn id)

end CoulombDynamics.Workspace.Sampling
