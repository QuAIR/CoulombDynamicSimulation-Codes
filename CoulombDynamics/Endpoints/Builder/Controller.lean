module

public import CoulombDynamics.Endpoints.Builder.Certificate
public import CoulombDynamics.Uniform.Stream.DFS

/-!
# Polynomial cursor space for the final-time program
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Builder

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead
open CoulombDynamics.Uniform.Stream.Cursor

variable {α β : Type} {s r : Overhead} {L n m C : ℕ} {p : Parameters} {T ε G : ℝ}
    {q : List α}

def stackPrice (r s : Overhead) : Overhead :=
  (const (r.slope+6)*input+2 + const (s+4).slope*input)*(s+1)

theorem stackPrice_eq (r s : Overhead) (L : ℕ) :
    stackPrice r s L = (gateExponent r L+2+(s+4).slope*L)*(s L+1) := rfl

theorem volume_bits (hn : n ≤ 2^gateExponent r L) (hg : G ≤ (2:ℝ)^gateExponent r L) :
    volume n G+1 ≤ 2^(gateExponent r L+2) := by
  have hx : ⌊G⌋₊ ≤ 2^gateExponent r L := by
    have he := Nat.floor_mono (show G ≤ ((2^gateExponent r L : ℕ) : ℝ) by simpa)
    rwa [Nat.floor_natCast] at he
  unfold volume
  rw [pow_add]
  have := Nat.two_pow_pos (gateExponent r L)
  omega

theorem stack_bound (s : Overhead) (hl : 1 ≤ L)
    (hn : n ≤ 2^gateExponent r L) (hg : G ≤ (2:ℝ)^gateExponent r L) :
    Walk.cursorBits (volume n G) (s L) (s L) ≤ stackPrice r s L := by
  rw [Walk.cursorBits,stackPrice_eq]
  exact Nat.mul_le_mul_right _ (Walk.digitBits_le (volume_bits hn hg) ((s+4).bits L hl))

/-- The consumer can process the stream incrementally. The cursor is the
entire mutable traversal state, apart from the state of the consumer. -/
theorem generate (x : Walk (volume n G) (s L) (s L) q) (hl : 1 ≤ L)
    (hn : n ≤ 2^gateExponent r L) (hg : G ≤ (2:ℝ)^gateExponent r L)
    (consume : β → α → β) (u : β) :
    x.feed consume (Walk.fuel (volume n G) (s L)) u = (q.foldl consume u,0) ∧
    x.activeSteps ≤ 2*((volume n G+1)*s L)+q.length ∧
    (∀ j, (x.feed consume j u).2 ≠ 0 ↔ j < x.activeSteps) ∧
    (∀ j, (x.feed consume j u).2 < 2^stackPrice r s L) ∧
    ∀ a, Within (s L) (s L) (dispatch (Walk.radix (volume n G) (s L)) x.code a) := by
  obtain ⟨he,ht,hj,hb,hd⟩ := x.controller consume u
  refine ⟨he,ht,hj,fun j => (hb j).trans_le ?_,hd⟩
  exact Nat.pow_le_pow_right (by decide) (stack_bound s hl hn hg)

theorem electron_bits (hi : Instance p n m C T ε) (r : Overhead)
    (hj : budgetLog n m T ε ≤ L) : n ≤ 2^gateExponent r L := by
  have h : n ≤ 2^budgetLog n m T ε := by exact_mod_cast hi.scale.1
  exact h.trans (Nat.pow_le_pow_right (by decide)
    (hj.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < r.slope+6))))

end CoulombDynamics.FinalTime.Builder
