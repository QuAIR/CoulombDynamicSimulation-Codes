module

public import CoulombDynamics.Partition.DispatchState

/-!
# The exact visible and hidden registers of a routed child call
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Execution Workspace ColorWord ControlWord Matrix
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 540000

variable {n m g N Q P S R w W k : ℕ} {J V σ : Type} {ξ T : ℝ}
  {A : Layout N S J V} {D : System n m g N w σ V}
  [Fintype J] [NeZero Q] (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (ha : A.Valid D Q P W ξ T)
  {p : Plan N Q P S w} (e : Pads k S R) (hr : R < 2^w)
  (hp : ∀ z : A.Names Q P, p.run (A.given D z) = A.requested D z hQ R)

def image : A.Joint D Q P ↪ Bits (Space N Q P S R w m g) :=
  (load m g p e).result ((A.prepared D Q P).trans (pad _ _))
    (routed hQ hξ ha R) (fun u => load_moves hQ hξ ha e u.1 u.2 p hr (hp u.2))

theorem moves_image :
    (load m g p e).MovesOn ((A.prepared D Q P).trans (pad _ _)) (image hQ hξ ha e hr hp) :=
  fun u => load_moves hQ hξ ha e u.1 u.2 p hr (hp u.2)

theorem image_child (z : A.Names Q P) (x : A.States D) :
    let F := A.splitAt z D hQ R
    (CleanMap.fixed (image hQ hξ ha e hr hp) z x) ∘ childPort =
      (F.child hQ hξ ha).embedding D (F.repack D x).1 := rfl

theorem image_phase (x : A.Joint D Q P) :
    image hQ hξ ha e hr hp x ∘ phasePort = A.phaseBits x.2 R := rfl

theorem image_key (x y : A.Joint D Q P)
    (h : rest childPort (image hQ hξ ha e hr hp x) = rest childPort (image hQ hξ ha e hr hp y)) :
    x.2 = y.2 := by
  have he : A.flags x.2 = A.flags y.2 := by
    funext i
    exact (rest_eq_iff _ _ _).mp h (.inl (.inr i)) (by rintro ⟨u,hu⟩; cases hu)
  funext j
  apply atHead_injective
  rw [← A.flags_head,← A.flags_head,he]

theorem image_hidden (z : A.Names Q P) (x y : A.States D)
    (h : ((A.splitAt z D hQ R).repack D x).2 = ((A.splitAt z D hQ R).repack D y).2) :
    rest childPort (CleanMap.fixed (image hQ hξ ha e hr hp) z x) =
      rest childPort (CleanMap.fixed (image hQ hξ ha e hr hp) z y) := by
  rw [rest_eq_iff]
  rintro ((a|a)|a|a) hn
  · exact congrFun ((A.splitAt z D hQ R).home_eq D x y h) a
  · rfl
  · rfl
  exact False.elim (hn ⟨a,rfl⟩)

theorem phase_action :
    (Procedure.quick (signList N Q P S R w m g)).Acts
      (image hQ hξ ha e hr hp) (A.signs D Q P R) 0 :=
  Procedure.quick_acts (A.phase_columns R phasePort _ Prod.snd (image_phase hQ hξ ha e hr hp))

theorem same_unitary {α : Type} {i j : Fintype α} {a b : DecidableEq α}
    {U : Matrix α α ℂ}
    (h : letI := i; letI := a; U ∈ unitaryGroup α ℂ) :
    letI := j; letI := b; U ∈ unitaryGroup α ℂ := by
  cases Subsingleton.elim i j
  cases Subsingleton.elim a b
  exact h

theorem acts_cast {X α : Type} [Fintype X] {p : Procedure X}
    {i j : DecidableEq X} {a b : Fintype α} {c d : DecidableEq α}
    {f : α ↪ Bits X} {U : Matrix α α ℂ} {ε : ℝ}
    (h : @Procedure.Acts X α _ i a c p f U ε) : @Procedure.Acts X α _ j b d p f U ε := by
  cases Subsingleton.elim i j
  cases Subsingleton.elim a b
  cases Subsingleton.elim c d
  exact h

include hξ ha in
theorem blocks_unitary (R : ℕ) :
    A.blocks D hQ R T P ∈ Matrix.unitaryGroup _ ℂ := by
  have he : (A.blocks D hQ R T P)ᴴ * A.blocks D hQ R T P = 1 := by
    refine blockDiagonal_gram _ (fun z => ?_)
    let F := A.splitAt z D hQ R
    rw [Split.operation_eq F hQ hξ ha]
    exact (Bank.inflate_unitary (F.repack D) (same_unitary ((F.child hQ hξ ha).target_unitary D T))).1
  exact ⟨he,mul_eq_one_comm.mp he⟩

end CoulombDynamics.Partition.Window.Dispatch
