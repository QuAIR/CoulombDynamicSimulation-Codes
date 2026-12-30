module

public import CoulombDynamics.Endpoints.Builder.Encoded
public import CoulombDynamics.Uniform.Stream.StackPort
public import CoulombDynamics.Uniform.Stream.TapePrice

/-!
# The numerical generator and the implemented quantum program
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open CoulombDynamics.Uniform.Rotation

variable {n m g C w d L : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {T ε : ℝ} {r : Overhead} {v : Mode}

abbrev Circuit (S : (Config n m g → ℂ) → Prop) (A : Op n m g) (ε : ℝ)
    (w : ℕ) (v : Mode) (p : Parameters) (T : ℝ) (r : Overhead) (L d : ℕ) :=
  let G := v.scans n * gateBound (r L) n m p T
  MarkedBuilt S A (3*ε/4) w G d (Builder.volume n G) (r L)

namespace Circuit

variable (x : Circuit S A ε w v p T r L d)

theorem account (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    x.base.walk.Account (Builder.stackPrice r r L)
      (v.scans n * gateBound (Walk.price r r L) n m p T) :=
  account_word (v:=v) (r:=r) x.base.walk hi hL

/-- Every independently chosen local approximation may be applied to
the finite tape. The same physical schedule remains valid. -/
theorem sound (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    let b := operationBits r L+1
    let G := v.scans n * gateBound (r L) n m p T
    let q := run (x.tape b)
    Delivered S A ε G d q ∧
      ∀ u, Execution.Pointwise (unitError b) q u → Delivered S A ε G d u := by
  let b := operationBits r L+1
  have he := x.tape_physical b
  have h₂ : unitError b + unitError b ≤ operationError r L := by
    rw [unitError,operationError]
    unfold b
    rw [pow_succ]
    field_simp
    linarith
  have h₁ := (le_add_of_nonneg_right (unitError_pos _).le).trans h₂
  have hd := fun {q' : DataProgram n m g w} => deliver (q':=q') hi hL
    (gate_exponent hi r hL v) x.base.clean x.base.length x.base.depth
  exact ⟨hd (he.mono h₁),fun _ hu => hd ((he.trans hu).mono h₂)⟩

include x in
theorem finite (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    FiniteProgram S A ε w v p T r L d := by
  let b := operationBits r L+1
  have hs := account x hi hL
  have hc := x.base.clean.weaken (show 3*ε/4 ≤ ε by linarith [hi.accuracy])
  have hl := x.marked.packet_length x.base.walk
  have hd := sound x hi hL
  dsimp only at hd
  rw [x.tape_eq] at hd
  exact ⟨x.base.p,x.base.printable,
    ⟨x.base.length,x.base.depth,⟨x.base.walk⟩,hc,hc.certified⟩,
    ⟨x.base.walk,hs⟩,x.sources,hl,x.packet_emit,x.packet_bounds,x.synchronized hs,
    (by rw [List.length_map]; exact hl),x.packet_pointwise b,hd⟩

end Circuit

end CoulombDynamics.FinalTime.Maker
