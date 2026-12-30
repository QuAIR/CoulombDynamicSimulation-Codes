import Results

/-! Small checks through the single client import. -/

open CoulombDynamics

#check FinalTime.simulations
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
#check FinalTime.online
#check Returns.online
#check Returns.absolute
#check FinalTime.prepared
#check Returns.prepared
#check Uniform.Reading.observe
#check FinalTime.shared
#check FinalTime.listed
#check Returns.shared
#check Uniform.Clock.Board.same_words
#check Uniform.Startup.configure
#check Uniform.Startup.configureCuts
#check Uniform.Clock.AbsoluteReadout.stamped
#check Workspace.Borrow.ColorMeter.embedded
#check Uniform.Field.Selection.both
#check Workspace.Borrow.Listing.InPlace.directory_marked
#check Returns.onlineComparison
#check Returns.preparedComparison
#check Uniform.Clock.Cluster.Periodic.serviced
#check Uniform.Clock.Board.fees_cover
#check Returns.matchingWord
#check Returns.irregularWord
#check Returns.RunSpec.at_prefix
#check FinalTime.Performs.owned
#check Returns.RunSpec.owned
#check FinalTime.Performs.nativeTrace
#check Returns.RunSpec.nativeTrace
#check Execution.Native.reflects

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

theorem ordered_controlled_word :
    (Native.circuit (Native.physical (Code.compile phaseCheck))).nativeWord =
      (Code.compile phaseCheck).map Native.instruction :=
  Native.ordered _

def transparentPair (e : Fin 2 ↪ Fin 2) : Gate (Fin 2) :=
  ⟨⟨2,Or.inr rfl,1,(unitaryGroup _ ℂ).one_mem⟩,e⟩

/-- Even a pair of identity operations on the same two wires has two
different native descriptions if we reverse the argument order. -/
example :
    let a := transparentPair (Function.Embedding.refl _)
    let b := transparentPair (Equiv.swap 0 1).toEmbedding
    Program.eval [a] = Program.eval [b] ∧
    (Native.circuit (Native.physical [a])).nativeWord ≠
      (Native.circuit (Native.physical [b])).nativeWord := by
  intro a b
  constructor
  · rw [Program.eval_singleton,Program.eval_singleton]
    exact (place_one (Function.Embedding.refl (Fin 2))).trans
      (place_one (Equiv.swap (0 : Fin 2) 1).toEmbedding).symm
  intro he
  have h : a = b := List.singleton_inj.mp (Native.reflects he)
  let first := fun g : Gate (Fin 2) =>
    g.wires ⟨0,by have := g.token.legal; omega⟩
  have hf : (0:Fin 2) = Equiv.swap (0:Fin 2) 1 0 := congrArg first h
  rw [Equiv.swap_apply_left] at hf
  exact zero_ne_one hf

theorem same_native_program :
    QuantumAlg.Algorithm.Solves
      (QuantumAlg.UnitaryExecution.Owned.algorithm
        (Native.circuit (Native.physical (Code.compile phaseCheck))))
      (Native.specification
        (place (Address.number Two).toEmbedding (Code.eval phaseCheck))
        (place_unitary _ (Code.unitary phaseCheck)) (Code.compile phaseCheck).length) :=
  Native.named_solves _ _ (Code.unitary phaseCheck) rfl

/-- Two accurate readings of consecutive integer times can produce
different signed answers for two equal gaps. -/
theorem independent_answers :
    |(1:ℝ) - Model.gridValue 2 3| ≤ Frame.unitError 2 ∧
    |(2:ℝ) - Model.gridValue 2 9| ≤ Frame.unitError 2 ∧
    Uniform.stampDiff 0 3 = 1 ∧ Uniform.stampDiff 3 9 = 2 := by
  norm_num [Model.gridValue,Frame.unitError,Uniform.stampDiff]

end CoulombDynamics.Tests
