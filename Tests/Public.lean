import Results

/-! Small checks through the single client import. -/

open CoulombDynamics

#check FinalTime.fullTable
#check FinalTime.antisymmetricPairs
#check FinalTime.fermions
#check FinalTime.directScan
#check Returns.upper
#check Returns.lowerPerInterval
#check Returns.matching
#check Returns.irregular
#check Returns.clusteredComparison
#check Returns.unboundedComparison
#check FinalTime.Maker.generators

open CoulombDynamics.Execution
open CoulombDynamics.Fermion
open Matrix

noncomputable section
namespace CoulombDynamics.Tests

abbrev Two := Unit ⊕ Unit

def w : Two := .inr ()
def d : Two := .inl ()
def input : Bits Two := fun _ => 0
def workOne : Bits Two := Function.update input w 1

def flipWork : Program Two := [unary w notPulse]

theorem work_action : Sends flipWork input workOne := unary_not w input

theorem work_joint :
    ampNorm (Program.eval flipWork *ᵥ ket input - ket input) = Real.sqrt 2 := by
  rw [work_action]
  apply different_kets
  intro he
  have : (1 : Bit) = 0 := by simpa [workOne, input] using congrFun he w
  exact one_ne_zero this

theorem work_marginal :
    distance (Function.Embedding.inl (α:=Unit)) (Program.eval flipWork *ᵥ ket input)
      (ket input) = 0 := by
  have h : ∀ i, (Sum.inl i : Two) ∉ Program.support flipWork := by
    intro i
    simp only [flipWork, Program.support_cons, Program.support_nil, Finset.union_empty,
      Gate.mem_support]
    rintro ⟨j,hj⟩
    cases (show (Sum.inr () : Two) = Sum.inl i from hj)
  rw [distance, marginal_untouched _ _ h, sub_self, Matrix.traceNorm_zero, zero_div]

def phaseCheck : Code Two :=
  Code.control 0 [.one () (phasePulse Real.pi)]

/-- The control is kept, all work stays zero, and the phase is exactly minus one. -/
theorem controlled_phase :
    Code.eval phaseCheck *ᵥ ket (Function.update input d 1) =
      -ket (Function.update input d 1) ∧ (Code.compile phaseCheck).length = 1 := by
  refine ⟨?_,rfl⟩
  let x := Function.update input d 1
  have hx : x (.inr ()) = 0 := by
    change Function.update input d 1 (.inr ()) = 0
    rw [Function.update_of_ne (by simp [d])]
    rfl
  have hu : SendsPhase [unary () (phasePulse Real.pi)] (x ∘ Sum.inl) (x ∘ Sum.inl) (-1) := by
    simpa [x, d, Complex.exp_pi_mul_I] using unary_phase () Real.pi (x ∘ Sum.inl)
  have hs := hu.onWires (Function.Embedding.inl (β:=Unit)) (x:=x) (y:=x) rfl
  have hh : (place Function.Embedding.inl (Code.eval [.one () (phasePulse Real.pi)]) *ᵥ
      ket x) = -ket x := by
    rw [SendsPhase, Program.eval_onWires, neg_one_smul] at hs
    exact hs
  rw [phaseCheck, Code.eval_control]
  funext y
  rw [controlled_mulVec]
  by_cases h : y (.inr ()) = 0
  · rw [ite_eq_left h]
    exact congrFun hh y
  · rw [ite_eq_right h, Pi.neg_apply]
    have hne : y ≠ x := fun he => h (he ▸ hx)
    change ket x y = -ket x y
    simp [ket_apply,hne]

theorem same_native_program :
    QuantumAlg.Algorithm.Solves
      (QuantumAlg.UnitaryExecution.Owned.algorithm
        (Native.circuit (Native.physical (Code.compile phaseCheck))))
      (Native.specification
        (place (Address.number Two).toEmbedding (Code.eval phaseCheck))
        (place_unitary _ (Code.unitary phaseCheck)) (Code.compile phaseCheck).length) :=
  Native.named_solves _ _ (Code.unitary phaseCheck) rfl

end CoulombDynamics.Tests
