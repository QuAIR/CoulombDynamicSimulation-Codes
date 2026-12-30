module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Bank

/-!
# Partial products of disjoint ideal operations

A physical index that is not a designated group head contributes the
identity. The group-to-row injection need not follow any chosen order.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Bank

open Execution Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {J I : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
  {A : J → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
  (slot : J ↪ I) (V : ∀ j, Matrix (A j) (A j) ℂ)

def factor (l : List I) (j : J) : Matrix (A j) (A j) ℂ :=
  if slot j ∈ l then V j else 1

def layer (l : List I) := Independent.product (fun j => factor slot V l j)

omit [DecidableEq J] [∀ j, Fintype (A j)] in
theorem layer_nil : layer slot V [] = 1 := by
  simp only [layer,factor,List.not_mem_nil,ite_false,Independent.one]

omit [DecidableEq J] [∀ j, Fintype (A j)] in
theorem layer_all [Fintype I] [Address I] :
    layer slot V (Address.entries _) = Independent.product V := by
  simp [layer,factor]

theorem layer_unitary (hu : ∀ j, V j ∈ unitaryGroup _ ℂ) (l : List I) :
    layer slot V l ∈ unitaryGroup _ ℂ := by
  apply Independent.unitary
  intro j
  rw [factor]
  split
  · exact hu _
  exact one_mem _

omit [DecidableEq J] [∀ j, Fintype (A j)] in
theorem layer_off (i : I) (h : i ∉ Set.range slot) : layer slot V [i] = 1 := by
  have hh (j : J) : slot j ≠ i := fun e => h ⟨j,e⟩
  simp only [layer,factor,List.mem_singleton,hh,ite_false,Independent.one]

omit [∀ j, Fintype (A j)] in
theorem layer_on (j : J) :
    layer slot V [slot j] = Subsystem.inflate (Equiv.piSplitAt j A) (V j) := by
  rw [← Independent.singleton V j]
  simp only [layer,factor,List.mem_singleton,slot.injective.eq_iff]

theorem layer_step {l : List I} {i : I} (h : i ∉ l) :
    layer slot V (i :: l) = layer slot V l * layer slot V [i] := by
  rw [layer,layer,layer,Independent.mul]
  congr 1
  funext j
  by_cases hj : slot j = i
  · simp [factor,hj,h]
  simp [factor,hj]

variable {β γ α : Type} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  [DecidableEq α] [Fintype α]

def inflator (r : α ≃ β × γ) : Matrix β β ℂ →* Matrix α α ℂ where
  toFun := Subsystem.inflate r
  map_one' := Subsystem.inflate_one r
  map_mul' := Subsystem.inflate_mul r

theorem inflate_unitary (r : α ≃ β × γ) {U : Matrix β β ℂ} (h : U ∈ unitaryGroup _ ℂ) :
    inflator r U ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff]
  change Subsystem.inflate r U * (Subsystem.inflate r U)ᴴ = 1
  rw [Subsystem.inflate_star,← Subsystem.inflate_mul,show U * Uᴴ = 1 from h.2,
    Subsystem.inflate_one]

end CoulombDynamics.Partition.Bank
