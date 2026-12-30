module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Layout

/-!
# Reflection about an initialized signal

The data wires remain free. The reflection tests exactly the complement
of those wires, with both sign conventions available for recovery.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Partition
open Function.Embedding

namespace Layout

set_option synthInstance.maxSize 1024

theorem reflection_entry {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (e : ι ↪ κ) (y x : κ) [Decidable (x ∈ Set.range e)] :
    reflection (encode e) y x =
      if y = x then (if x ∈ Set.range e then -1 else 1) else 0 := by
  classical
  by_cases hx : x ∈ Set.range e
  · rw [ite_eq_left hx]
    obtain ⟨i,rfl⟩ := hx
    simp [reflection, Matrix.mul_apply, e.injective.eq_iff, Matrix.one_apply]
    split <;> norm_num
  · have hn (i : ι) : x ≠ e i := fun h => hx ⟨i,h.symm⟩
    simp [reflection, Matrix.mul_apply, hn, Matrix.one_apply, hx]

variable {D S : Type} {p b c : ℕ}

theorem start_iff (x : Reg D S p b c) :
    x ∈ Set.range (Grid.start (Bits D) (0 : Bits S) p b c) ↔
      encodeReg D S p b c x ∘ Sum.inr = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [← Function.Embedding.trans_apply, start]
    rfl
  · intro h
    refine ⟨x.1.1.1.1,(encodeReg _ _ _ _ _).injective ?_⟩
    rw [← Function.Embedding.trans_apply, start]
    funext i
    rcases i with i|i
    · rfl
    · exact (congrFun h i).symm

variable [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]

abbrev projector (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) := reflection (encode (Grid.start (Bits D) (0 : Bits S) p b c))

def sign (x : Bits (Extra S p b c)) : ℂ := if x = 0 then -1 else 1

theorem projector_entry (y x : Reg D S p b c) :
    projector D S p b c y x =
      if y = x then sign (encodeReg D S p b c x ∘ Sum.inr) else 0 := by
  classical
  rw [projector, reflection_entry, sign]
  simp only [start_iff]

def mirror {A : Type} [Fintype A] [Address A] [DecidableEq A]
    {M : Matrix (Reg D S p b c) (Reg D S p b c) ℂ}
    (R : Code (Extra S p b c ⊕ A)) (a : Bits (Extra S p b c) → ℂ)
    (ha : ∀ z, SendsPhase (Code.compile R) (Sum.elim z 0) (Sum.elim z 0) (a z))
    (hm : ∀ y x, M y x =
      if y = x then a (encodeReg D S p b c x ∘ Sum.inr) else 0) :
    Exact (encodeReg D S p b c) M := by
  refine Exact.byColumns (Code.onWires (Exact.insert inr A) R) ?_
  intro x
  simp only [hm, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Code.eval, Code.compile_onWires]
  apply SendsPhase.onWires _ _ rfl
  rw [Exact.insert_read]
  exact ha _

variable (D S p b c)

def positive : Exact (encodeReg D S p b c) (projector D S p b c) :=
  mirror (Reflection.reflect _) sign Reflection.reflect_sends projector_entry

def negative : Exact (encodeReg D S p b c) (-(projector D S p b c)) :=
  mirror (Reflection.opposite _) (-sign) Reflection.opposite_sends (by
    intro y x
    rw [Matrix.neg_apply, projector_entry, Pi.neg_apply]
    split <;> simp)

theorem gates_positive :
    (positive D S p b c).gates = 10*Fintype.card (Extra S p b c)+3 := by
  change (Code.onWires _ (Reflection.reflect (Extra S p b c))).length = _
  rw [Code.length_onWires, Reflection.length_reflect]

theorem gates_negative :
    (negative D S p b c).gates = 10*Fintype.card (Extra S p b c)+7 := by
  change (Code.onWires _ (Reflection.opposite (Extra S p b c))).length = _
  rw [Code.length_onWires, Reflection.length_opposite]

theorem width_positive :
    (positive D S p b c).width = Fintype.card (Extra S p b c)+1 := Fintype.card_fin _

theorem width_negative :
    (negative D S p b c).width = Fintype.card (Extra S p b c)+1 := Fintype.card_fin _

end Layout
end CoulombDynamics.Leaf
