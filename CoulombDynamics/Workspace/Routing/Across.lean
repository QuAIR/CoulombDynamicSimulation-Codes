module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Parallel
public import CoulombDynamics.Workspace.Borrow.Controlled

/-!
# Compiling disjoint switch banks

Each local code fragment acts on its own embedded wires. The complete
basis state outside the union of the embeddings is unchanged.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow

variable {I W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]

theorem sequential_moves (e : I → U ↪ W) (p : I → Code U)
    (he : ∀ i j, i ≠ j → Apart (e i) (e j)) (l : List I) (hl : l.Nodup)
    {x y : Bits W} (h : ∀ i ∈ l, Moves (p i) (x ∘ e i) (y ∘ e i))
    (ho : ∀ w, (∀ i ∈ l, w ∉ Set.range (e i)) → x w = y w) :
    Moves (sequential (fun i => Code.onWires (e i) (p i)) l) x y := by
  induction l generalizing x with
  | nil =>
    have hx : x = y := funext fun w => ho w (by simp)
    exact hx ▸ Moves.nil _
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let z := overwrite (e i) (y ∘ e i) x
    have hm : Moves (Code.onWires (e i) (p i)) x z := by
      apply Moves.onWires
      · rw [show z ∘ e i = y ∘ e i from overwrite_comp ..]
        exact h i List.mem_cons_self
      exact rest_overwrite ..
    rw [sequential,List.flatMap_cons]
    refine hm.append (ih hl ?_ ?_)
    · intro j hj
      have heq : z ∘ e j = x ∘ e j := by
        funext t
        apply overwrite_outside
        rintro ⟨u,hu⟩
        exact he i j (by rintro rfl; contradiction) u t hu
      rw [heq]
      exact h j (List.mem_cons_of_mem _ hj)
    intro w hw
    by_cases hw' : w ∈ Set.range (e i)
    · obtain ⟨u,rfl⟩ := hw'
      exact overwrite_inside _ _ _ _
    refine (overwrite_outside _ _ _ hw').trans (ho w ?_)
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hw'
    exact hw j hj

variable [Fintype I] [Address I]

def across (e : I → U ↪ W) (p : I → Code U) :=
  sweep (fun i => Code.onWires (e i) (p i))

omit [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U] in
theorem across_printable {w : ℕ} (e : I → U ↪ W) (p : I → Code U)
    (h : ∀ i, Code.Printable w (p i)) : Code.Printable w (across e p) :=
  sweep_printable _ (fun i => (h i).onWires _)

def across_labelled {w : ℕ} (e : I → U ↪ W) (p : I → Code U)
    (h : ∀ i, Code.Labelled w (p i)) : Code.Labelled w (across e p) :=
  sweep_labelled _ (fun i => (h i).onWires _)

theorem across_moves (e : I → U ↪ W) (p : I → Code U)
    (he : ∀ i j, i ≠ j → Apart (e i) (e j))
    {x y : Bits W} (h : ∀ i, Moves (p i) (x ∘ e i) (y ∘ e i))
    (ho : ∀ w, (∀ i, w ∉ Set.range (e i)) → x w = y w) :
    Moves (across e p) x y :=
  sequential_moves e p he _ (Address.nodup _) (fun i _ => h i)
    (fun w hw => ho w (fun i => hw i (by simp)))

omit [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] in
theorem across_length (e : I → U ↪ W) (p : I → Code U) {d : ℕ}
    (h : ∀ i, (p i).length ≤ d) : (across e p).length ≤ Fintype.card I * d := by
  simp only [across,length_sweep,Code.length_onWires]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)

omit [Fintype U] [Fintype W] in
theorem across_depth (e : I → U ↪ W) (p : I → Code U) {d : ℕ}
    (he : ∀ i j, i ≠ j → Apart (e i) (e j))
    (h : ∀ i, (p i).length ≤ d) : RunsIn (Code.compile (across e p)) d :=
  parallel_sweep e p (fun i => (RunsIn.sequential _).weaken
    (by rw [Code.length_compile]; exact h i)) he

def twins (i : I) : (Unit ⊕ Unit) ↪ I ⊕ I where
  toFun := Sum.map (fun _ => i) (fun _ => i)
  inj' := by rintro (a|a) (b|b) h <;> simp_all

omit [Fintype I] [Address I] in
theorem twins_apart (i j : I) (h : i ≠ j) : Apart (twins i) (twins j) := by
  rintro (a|a) (b|b) <;> simp [twins,h]

def swapRows (I : Type) [Fintype I] [Address I] : Code (I ⊕ I) :=
  across twins (fun _ => swapBits (.inl ()) (.inr ()))

theorem swapRows_length (I : Type) [Fintype I] [Address I] :
    (swapRows I).length ≤ 3 * Fintype.card I := by
  rw [mul_comm]
  exact across_length _ _ (fun _ => swapBits_length _ _)

theorem swapRows_moves [DecidableEq I] (x y : Bits I) :
    Moves (swapRows I) (Sum.elim x y) (Sum.elim y x) := by
  apply across_moves _ _ twins_apart
  · intro i
    let v : Bits (Unit ⊕ Unit) := Sum.elim (fun _ => x i) (fun _ => y i)
    convert swapBits_moves (.inl ()) (.inr ()) v using 1
    · funext j
      cases j <;> rfl
    funext j
    rcases j with ⟨⟩|⟨⟩ <;> simp [v,twins]
  rintro (i|i) h
  · exact False.elim (h i ⟨.inl (),rfl⟩)
  exact False.elim (h i ⟨.inr (),rfl⟩)

end CoulombDynamics.Workspace.Routing
