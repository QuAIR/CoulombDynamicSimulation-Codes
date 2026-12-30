module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Layers
public import CoulombDynamics.Partition.Staging

/-!
# Clean error of an array on disjoint ideal factors

Physical calls are scheduled in parallel. The proof replaces ideal
prefixes sequentially, using the norm bound on an arbitrary spectator.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Bank

open Execution Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {J I W α : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
  {A : J → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
  [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
  (slot : J ↪ I) (V : ∀ j, Matrix (A j) (A j) ℂ)
  (lift : Matrix (∀ j, A j) (∀ j, A j) ℂ →* Matrix α α ℂ)
  (p : I → Program W) (e : α ↪ Bits W) (ε : ℝ)

theorem line_clean (hu : ∀ j, V j ∈ unitaryGroup _ ℂ)
    (hl : ∀ U, U ∈ unitaryGroup _ ℂ → lift U ∈ unitaryGroup _ ℂ)
    (hp : ∀ i, Clean e (fun _ => True) (p i) (lift (layer slot V [i])) ε)
    (l : List I) (hn : l.Nodup) :
    Clean e (fun _ => True) (line p l) (lift (layer slot V l)) (l.length*ε) := by
  induction l with
  | nil =>
    rw [layer_nil,map_one,List.length_nil,Nat.cast_zero,zero_mul]
    exact Clean.nil _ _
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [line,List.flatMap_cons,layer_step _ _ hi,map_mul,List.length_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm]
    exact (hp i).append (ih hn) (hl _ (layer_unitary slot V hu [i])) (fun _ _ => trivial)

theorem array_error [Fintype I] [Address I] (hu : ∀ j, V j ∈ unitaryGroup _ ℂ)
    (hl : ∀ U, U ∈ unitaryGroup _ ℂ → lift U ∈ unitaryGroup _ ℂ)
    (hε : 0 ≤ ε)
    (on : ∀ j, ‖Program.eval (p (slot j)) * encode e -
      encode e * lift (Subsystem.inflate (Equiv.piSplitAt j A) (V j))‖ ≤ ε)
    (off : ∀ i, i ∉ Set.range slot → ∀ x, Sends (p i) (e x) (e x)) :
    ‖Program.eval (array p) * encode e - encode e * lift (Independent.product V)‖ ≤
      Fintype.card I * ε := by
  have hp (i : I) : Clean e (fun _ => True) (p i) (lift (layer slot V [i])) ε := by
    apply Clean.of_operator
    by_cases h : i ∈ Set.range slot
    · obtain ⟨j,rfl⟩ := h
      rw [layer_on]
      exact on j
    rw [layer_off _ _ i h,map_one]
    exact (CleanMap.identity_on (off i h)).le.trans hε
  have he := line_clean slot V lift p e ε hu hl hp _ (Address.nodup _)
  rw [layer_all,Address.length] at he
  exact he.operator (by positivity)

end CoulombDynamics.Partition.Bank