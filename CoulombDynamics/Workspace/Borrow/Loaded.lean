module

public import CoulombDynamics.Workspace.Borrow.Replica
public import CoulombDynamics.Workspace.Borrow.Sectors
public import CoulombDynamics.Workspace.Borrow.Mark

/-!
# Clean evaluation inside a compact window

The loading program is run once and reversed after the child program.
Only the occupied data fields enter the child state space, which may
depend on the seed. All other rows are arbitrary spectators.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding
open scoped Matrix.Norms.L2Operator Classical

variable {W D R X J α β : Type} {K : β → Type}
  [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [∀ z, Fintype (K z)] [∀ z, DecidableEq (K z)]

structure Loaded (g : (J → α) × β ↪ Bits W) (tag : X ↪ W) (r : β ↪ Bits X)
    (f : D ⊕ R ↪ W) (s : (z : β) → K z ↪ J) (d : (z : β) → (K z → α) ↪ Bits D) : Prop where
  tags (x : J → α) (z : β) : g (x,z) ∘ tag = r z
  view (x : J → α) (z : β) : g (x,z) ∘ inl.trans f = d z (x ∘ s z)
  work (x : J → α) (z : β) (i : R) : g (x,z) (f (.inr i)) = 0
  outside (x y : J → α) (z : β) :
    rest (inl.trans f) (g (y,z)) = rest (inl.trans f) (g (x,z)) ↔
      ∀ i, i ∉ Set.range (s z) → y i = x i

variable {g e : (J → α) × β ↪ Bits W} {tag : X ↪ W} {r : β ↪ Bits X}
  {f : D ⊕ R ↪ W} {s : (z : β) → K z ↪ J} {d : (z : β) → (K z → α) ↪ Bits D}

omit [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [∀ z, Fintype (K z)] [∀ z, DecidableEq (K z)] [DecidableEq R] [DecidableEq D] [Fintype R] in
theorem Loaded.restriction (h : Loaded g tag r f s d) (z : β)
    (L : Matrix (K z → α) (K z → α) ℂ) :
    Restriction (inl.trans f) (fixSeed g z) (d z) (fun x => x ∘ s z) L (replica (s z) L) where
  view x := h.view x z
  entries x y := by
    rw [replica_apply]
    congr 1
    exact if_congr (h.outside x y z).symm rfl rfl
  closed x a _ := by
    refine ⟨Function.extend (s z) a x,funext (fun i => (s z).injective.extend_apply a x i),?_⟩
    exact (h.outside x _ z).mpr fun i hi => Function.extend_apply' _ _ _ hi

theorem Loaded.clean (h : Loaded g tag r f s d) (ha : Apart tag f)
    {p : Program W} (hp : ∀ x, Sends p (e x) (g x))
    {q : Program (D ⊕ R)} {η : ℝ} (hη : 0 ≤ η)
    {L : (z : β) → Matrix (K z → α) (K z → α) ℂ}
    (hq : ∀ z, ‖Program.eval q * encode ((d z).trans (pad D R)) -
        encode ((d z).trans (pad D R)) * L z‖ ≤ η) :
    ‖Program.eval (sandwich p (Program.onWires f q)) * encode e -
      encode e * blockDiagonal (fun z => replica (s z) (L z))‖ ≤ η := by
  apply Clean.operator _ hη
  apply sandwich_clean hp
  exact sectors_clean ha h.tags hη fun z =>
    fixed_clean (h.restriction z (L z)) (fun x => h.work x z) (hq z)

end CoulombDynamics.Workspace.Borrow
