module

public import CoulombDynamics.Partition.DispatchViews

/-!
# One physical, coherently selected child invocation

The program receives a single padded child array. The logical target may
vary with every seed. The residual includes the entire reversible route.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Execution ColorWord ControlWord Matrix
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 560000

variable {n m g N Q P S R w W k : ℕ} {J V σ : Type} {ξ T ε : ℝ}
  {A : Layout N S J V} {D : System n m g N w σ V}
  [Fintype J] [NeZero Q] (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (ha : A.Valid D Q P W ξ T)
  {p : Plan N Q P S w} (e : Pads k S R) (hr : R < 2^w)
  (hp : ∀ z : A.Names Q P, p.run (A.given D z) = A.requested D z hQ R)
  {c : Procedure (Array R w m g)}

def ChildActs (c : Procedure (Array R w m g)) (ε : ℝ) :=
  ∀ z : A.Names Q P,
    let B := (A.splitAt z D hQ R).child hQ hξ ha
    c.Acts (B.embedding D) (B.target D T) ε

theorem single_key (hc : ChildActs hQ hξ ha c ε) (z : A.Names Q P) :
    (Procedure.place childPort c).Acts (CleanMap.fixed (image hQ hξ ha e hr hp) z)
      ((A.splitAt z D hQ R).operation D T) ε := by
  let F := A.splitAt z D hQ R
  rw [Split.operation_eq _ hQ hξ ha]
  exact Procedure.Acts.place childPort (acts_cast (hc z)) _ (F.repack D)
    (image_child hQ hξ ha e hr hp z) (image_hidden hQ hξ ha e hr hp z)

theorem all_keys (hc : ChildActs hQ hξ ha c ε) :
    (Procedure.place childPort c).Acts (image hQ hξ ha e hr hp)
      (A.blocks D hQ R T P) ε := by
  let t : A.Names Q P := fun _ => ((0,.inr true),1)
  exact Procedure.conditioned childPort c _ (image_key hQ hξ ha e hr hp) _
    (hc t).nonneg (single_key hQ hξ ha e hr hp hc)

theorem kernel_acts (hc : ChildActs hQ hξ ha c ε) :
    (kernel m g N Q P S c).Acts (image hQ hξ ha e hr hp)
      ((A.batch D Q P T).invoke R) ε := by
  rw [A.batch_invoke D hQ]
  exact ((all_keys hQ hξ ha e hr hp hc).serial (phase_action hQ hξ ha e hr hp)
    (blocks_unitary hQ hξ ha R)).weaken (le_of_eq (add_zero _))

include hr hp in
theorem applyCall_acts (hc : ChildActs hQ hξ ha c ε) :
    (applyCall m g p e c).Acts (A.prepared D Q P) ((A.batch D Q P T).invoke R) ε := by
  have hm := (moves_image hQ hξ ha e hr hp).bracket (kernel_acts hQ hξ ha e hr hp hc)
  exact Procedure.Acts.changeEq (Procedure.Acts.allocate hm.changeEq)

end CoulombDynamics.Partition.Window.Dispatch
