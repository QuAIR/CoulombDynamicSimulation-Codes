module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Spectator

/-!
# Equality of local and expanded projected entries

The expanded test includes an identity on the remaining wires.
Projecting the actual local circuit onto its clean auxiliaries yields
precisely the same matrix, also on invalid encodings.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace
open Function.Embedding Network
set_option synthInstance.maxSize 2048

namespace RawScheme

variable {I U D W A : Type} [Fintype I] [Address I] [DecidableEq I] [Fintype U] [Address U] [DecidableEq U]
  [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]
  {b s q : ℕ} (p : RawScheme I b) (e : I ↪ U) (r : I → Bool)

theorem expanded_forward (s : ℕ) (x y : Bits U) :
    ((p.expanded e).protect.check s (mask e r)).forward.run x = y ↔
      (p.protect.check s r).forward.run (x ∘ e) = y ∘ e ∧ rest e y = rest e x := by
  change (p.expanded e).protect.move.run x = _ ↔ _
  rw [expanded_protect]
  constructor
  · rintro rfl
    rw [overwrite_comp,rest_overwrite]
    exact ⟨rfl,rfl⟩
  · rintro ⟨he,hr⟩
    exact bits_ext e ((overwrite_comp _ _ _).trans he) ((rest_overwrite _ _ _).trans hr.symm)

omit [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
    [Fintype A] [DecidableEq A] in
omit [Address I] [Address U] in
theorem rest_insert (A : Type) (x y : Bits U) :
    rest (Exact.insert e A) (Sum.elim x 0) = rest (Exact.insert e A) (Sum.elim y 0) ↔
      rest e x = rest e y := by
  refine ⟨fun h => ?_,Exact.insert_rest _ _⟩
  apply (rest_eq_iff _ _ _).mpr
  intro i hi
  apply (rest_eq_iff _ _ _).mp h (.inl i)
  rintro ⟨j|j,hj⟩
  · exact hi ⟨j, Sum.inl.inj hj⟩
  · contradiction

theorem expanded_projection (s : ℕ) (x y : Bits U) :
    let P := p.protect.check s r
    let Q := (p.expanded e).protect.check s (mask e r)
    Code.eval (Code.onWires (Exact.insert e P.Aux) P.circuit) (Sum.elim y 0) (Sum.elim x 0) =
      Code.eval Q.circuit (Sum.elim y 0) (Sum.elim x 0) := by
  dsimp only
  rw [Code.eval_onWires,place_apply,Exact.insert_read,Exact.insert_read,
    Checked.projected,Checked.projected,
    if_congr (rest_insert e _ y x) rfl rfl,
    if_congr (and_congr (expanded_ok p e r s x) (expanded_forward p e r s x y)) rfl rfl]
  have hphase :
      ((p.expanded e).protect.check s (mask e r)).phase x = (p.protect.check s r).phase (x ∘ e) := rfl
  rw [hphase]
  by_cases hr : rest e y = rest e x <;> simp [hr]

end RawScheme
end CoulombDynamics.Leaf
