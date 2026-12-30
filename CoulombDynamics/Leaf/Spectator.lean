module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Reports

/-!
# Checking a local move with spectator wires

The extending network is used solely to prove the projected matrix
equality. The actual circuit will run the local round-trip test only on
the selected wires, without copying spectator data.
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

def expanded : RawScheme U b :=
  let input : Network U I := route e
  let out := input.thenNet p.move
  { move := Expr.assemble fun j =>
      if h : j ∈ Set.range e then out.thenNet (bit h.choose) else bit j
    enabled := input.thenNet p.enabled
    allow := input.thenNet p.allow
    angle := input.thenNet p.angle }

theorem expanded_move (x : Bits U) :
    (p.expanded e).move.run x = overwrite e (p.move.run (x ∘ e)) x := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    have ht : e i ∈ Set.range e := Set.mem_range_self _
    simp only [expanded,Expr.assemble_run,dite_eq_left ht,run_thenNet,run_bit,run_route,
      overwrite_inside,e.injective ht.choose_spec]
  · simp only [expanded,Expr.assemble_run,dite_eq_right hj,run_bit,overwrite_outside _ _ _ hj]

theorem Displays.expanded {p : RawScheme I b} {e : I ↪ U} {x y : Bits U} {j : ℕ} {a : Polar}
    (h : p.Displays s j (x ∘ e) (y ∘ e) a) (hr : rest e x = rest e y) :
    (p.expanded e).Displays s j x y a := by
  refine ⟨?_,h.enabled,h.allow,h.angle⟩
  intro ha
  rw [expanded_move,h.move ha]
  exact bits_ext e (overwrite_comp _ _ _) ((rest_overwrite _ _ _).trans hr)

def mask (e : I ↪ U) (r : I → Bool) : U → Bool :=
  Function.extend e r (fun _ => false)

omit [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] [Address I] [Address U] in
theorem mask_act (x : Bits U) :
    Mask.act (mask e r) x = overwrite e (Mask.act r (x ∘ e)) x := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    rw [overwrite_inside]
    simp only [Mask.act,mask,e.injective.extend_apply,Function.comp_apply]
  · rw [overwrite_outside _ _ _ hj]
    simp only [Mask.act,mask,Function.extend_apply' _ _ _ hj,Bool.false_eq_true,ite_false]

theorem expanded_protect (x : Bits U) :
    (p.expanded e).protect.move.run x = overwrite e (p.protect.move.run (x ∘ e)) x := by
  rw [protect_run,expanded_move,protect_run]
  change (if p.enabled.run (x ∘ e) () = 1 then _ else _) = _
  split <;> simp

theorem expanded_inverse (s : ℕ) (x : Bits U) :
    ((p.expanded e).protect.check s (mask e r)).backward.run x =
      overwrite e ((p.protect.check s r).backward.run (x ∘ e)) x := by
  simp only [Scheme.check,run_thenNet,Mask.run,mask_act,expanded_protect,overwrite_comp]
  apply bits_ext e
  · simp
  · simp

theorem expanded_ok (s : ℕ) (x : Bits U) :
    ((p.expanded e).protect.check s (mask e r)).ok x ↔ (p.protect.check s r).ok (x ∘ e) := by
  unfold Checked.ok Partial.accepted
  rw [expanded_inverse]
  change (_ ∧ overwrite e ((p.protect.check s r).backward.run ((p.expanded e).protect.move.run x ∘ e))
      ((p.expanded e).protect.move.run x) = x) ↔ _
  rw [expanded_protect,overwrite_comp]
  refine and_congr Iff.rfl ⟨fun h => ?_,fun h => ?_⟩
  · have he := congrArg (fun y => y ∘ e) h
    rw [overwrite_comp] at he
    exact he
  · apply bits_ext e
    · rw [overwrite_comp]
      exact h
    · rw [rest_overwrite,rest_overwrite]

end RawScheme
end CoulombDynamics.Leaf
