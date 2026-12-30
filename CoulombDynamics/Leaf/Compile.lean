module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Action

/-!
# Criteria for an addressed reversible implementation

Admissions and phases are verified only on the encoded columns. The
candidate inverse must return a valid encoding on successful legal
outputs. The built-in round-trip test then rules out cross terms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace

variable {ι α β : Type*} {D W I : Type}
  [Fintype I] [Address I] [DecidableEq I] [Fintype D] [Address D] [DecidableEq D] [Fintype W] [Address W] [DecidableEq W]

def packBits (e : ι ↪ Bits D) (c : Bits W ≃ α) : ι × α ↪ Bits (D ⊕ W) :=
  (Function.Embedding.prodMap e c.symm.toEmbedding).trans (splitBits D W).symm.toEmbedding

omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] [Address D] [Address W] in
theorem packBits_apply (e : ι ↪ Bits D) (c : Bits W ≃ α) (x : ι) (a : α) :
    packBits e c (x,a) = Sum.elim (e x) (c.symm a) := rfl

omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] [Address D] [Address W] in
theorem packBits_read (e : ι ↪ Bits D) (c : Bits W ≃ α) (x : ι) (u : Bits W) :
    packBits e c (x,c u) = Sum.elim (e x) u := by
  rw [packBits_apply, c.symm_apply_apply]

omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] [Address D] [Address W] in
theorem range_packBits (e : ι ↪ Bits D) (c : Bits W ≃ α) (x : Bits D) (u : Bits W) :
    Sum.elim x u ∈ Set.range (packBits e c) ↔ x ∈ Set.range e := by
  constructor
  · rintro ⟨⟨y,a⟩,h⟩
    exact ⟨y, funext (fun d => congrFun h (Sum.inl d))⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_, packBits_read e c y u⟩

namespace Checked

set_option synthInstance.maxSize 1024

variable {b : ℕ} {K : Channel ι α} {P : Checked I b}

structure Compiles (P : Checked I b) (E : ι × α ↪ Bits I) (K : Channel ι α) : Prop where
  allow : ∀ x, P.allow.run (E x) () = 1 ↔ K.amp x ≠ 0
  forward : ∀ x, K.amp x ≠ 0 → P.forward.run (E x) = E (K.forward x)
  backward : ∀ x, K.amp x ≠ 0 → P.backward.run (E (K.forward x)) = E x
  phase : ∀ x, K.amp x ≠ 0 → cis (P.phase (E x)) = K.amp x
  stable : ∀ z, P.ok z → P.forward.run z ∈ Set.range E → z ∈ Set.range E

variable {E : ι × α ↪ Bits I} (h : P.Compiles E K)

include h in
theorem Compiles.ok (x : ι × α) : P.ok (E x) ↔ K.amp x ≠ 0 := by
  refine ⟨fun hx => (h.allow x).mp hx.1, fun hx => ⟨(h.allow x).mpr hx, ?_⟩⟩
  rw [h.forward x hx, h.backward x hx]

include h in
theorem Compiles.equality [DecidableEq ι] [DecidableEq α] (x y : ι × α) :
    Code.eval P.circuit (Sum.elim (E y) 0) (Sum.elim (E x) 0) = K.core y x := by
  simp only [P.projected, Channel.core_apply, h.ok x]
  by_cases hx : K.amp x = 0
  · simp [hx]
  · simp [hx, h.phase _ hx, h.forward _ hx, E.injective.eq_iff]

include h in
theorem Compiles.separate (x y : Bits I)
    (hn : Code.eval P.circuit (Sum.elim x 0) (Sum.elim y 0) ≠ 0) :
    x ∈ Set.range E ↔ y ∈ Set.range E := by
  rw [P.projected] at hn
  split at hn
  next hv =>
    rw [← hv.2]
    refine ⟨h.stable y hv.1, ?_⟩
    rintro ⟨z,rfl⟩
    exact ⟨_, (h.forward _ ((h.ok _).mp hv.1)).symm⟩
  · contradiction

theorem Compiles.action [DecidableEq ι] [DecidableEq α] {Q : Checked (D ⊕ W) b}
    {e : ι ↪ Bits D} {c : Bits W ≃ α} (h : Q.Compiles (packBits e c) K) :
    Action e c K Q.circuit := by
  constructor
  · intro x y u v
    simpa only [packBits_read, localEntry] using h.equality (y,c v) (x,c u)
  · intro x y u v hn
    simpa only [range_packBits] using h.separate (Sum.elim x u) (Sum.elim y v) hn

end Checked
end CoulombDynamics.Leaf
