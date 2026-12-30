module

public import CoulombDynamics.Leaf.DirectScan
public import CoulombDynamics.Leaf.WindowLeaf
public import CoulombDynamics.Partition.PrintedSolver
public import CoulombDynamics.Endpoints.Builder.Programs
public import CoulombDynamics.Uniform.Stream.Families
public import CoulombDynamics.Endpoints.Maker.Circuits
public import CoulombDynamics.Endpoints.Maker.Generators

/-!
# Theorem 1. Three final-time compilers and the specified-pair extension
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Builder Fermion Workspace.Borrow

/-- Instantiate the leaf algorithms, routing tree, antisymmetric borrowing
and small-instance fallback before choosing any input or accuracy. -/
theorem families (g C : ℕ) (hg : 1 ≤ g) :
    (∃ r, LabelledFamily .full g C r) ∧
    (∃ r, LabelledFamily .scan g C r) ∧
    (∀ c, ∃ r, PairFamily g C c r) ∧
    ∃ r, FermionFamily g C r := by
  obtain ⟨⟨r,⟨a⟩⟩,⟨s,⟨b⟩⟩,c,⟨t,⟨d⟩⟩⟩ := Maker.generators hg C
  refine ⟨⟨_,a.steps⟩,⟨_,b.steps⟩,?_,_,d.steps⟩
  intro k
  obtain ⟨u,⟨f⟩⟩ := c k
  exact ⟨_,f.steps⟩

variable {g : ℕ}

/-- Linear workspace up to logarithms. The depth factor is independent
of the evolution time at fixed logarithmic scale. -/
theorem fullTable (hg : 1 ≤ g) (C : ℕ) :
    ∃ r : Overhead, ∀ {n m : ℕ} {p : Parameters} {T ε : ℝ}, Instance p n m C T ε →
      let L := budgetLog n m T ε
      FiniteProgram Labelled (lab p T : Op n m g) ε (n*r L) .full p T r L
        ⌊(r L:ℝ)*budget n m p T*depthFactor C n L⌋₊ := by
  obtain ⟨r,⟨f⟩⟩ := (Maker.generators hg C).1
  refine ⟨guardedRate r,?_⟩
  intro n m p T ε hi
  let a := fun i => DyadicSample.ofFloor i ε
  obtain ⟨j,hj,_⟩ := terminating a hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  exact Maker.Circuit.finite ((Maker.Output.display hi (witness p T) a hj
    (f hi (witness p T) a j hj)).fullCircuit hi le_rfl) hi le_rfl

/-- Arbitrary labelled input in logarithmic-polynomial workspace, with
a separate linear scan through the records at each access. -/
theorem directScan (hg : 1 ≤ g) (C : ℕ) :
    ∃ r : Overhead, ∀ {n m : ℕ} {p : Parameters} {T ε : ℝ}, Instance p n m C T ε →
      let L := budgetLog n m T ε
      FiniteProgram Labelled (lab p T : Op n m g) ε (r L) .scan p T r L
        ⌊n*gateBound (r L) n m p T⌋₊ := by
  obtain ⟨r,⟨f⟩⟩ := (Maker.generators hg C).2.1
  refine ⟨guardedRate r,?_⟩
  intro n m p T ε hi
  let a := fun i => DyadicSample.ofFloor i ε
  obtain ⟨j,hj,_⟩ := terminating a hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  exact Maker.Circuit.finite ((Maker.Output.display hi (witness p T) a hj
    (f hi (witness p T) a j hj)).scanCircuit) hi le_rfl

/-- Specified disjoint pairs, with a constant reciprocal density bound.
The pairing is fixed for the entire computation. -/
theorem antisymmetricPairs (hg : 1 ≤ g) (C c : ℕ) :
    ∃ r : Overhead, ∀ {n m k : ℕ} {p : Parameters} {T ε : ℝ}, Instance p n m C T ε →
      n ≤ c*k → ∀ e : Pairing n k,
      let L := budgetLog n m T ε
      FiniteProgram (Paired e) (lab p T : Op n m g) ε (r L) .borrowed p T r L
        ⌊gateBound (r L) n m p T⌋₊ := by
  obtain ⟨r,⟨f⟩⟩ := (Maker.generators hg C).2.2.1 c
  refine ⟨guardedRate r,?_⟩
  intro n m k p T ε hi hk e
  let a := fun i => DyadicSample.ofFloor i ε
  obtain ⟨j,hj,_⟩ := terminating a hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  let y := f hi (witness p T) a j hj k hk e
  exact Maker.Circuit.finite (Maker.Low.circuit (guardedRate r) _
    (y.widen hi.time (Maker.rate_guard r hi (witness p T) a hj))) hi le_rfl

/-- Fermionic input. No record pairing or additional supply of clean
borrowed bits is required from the caller. -/
theorem fermions (hg : 1 ≤ g) (C : ℕ) :
    ∃ r : Overhead, ∀ {n m : ℕ} {p : Parameters} {T ε : ℝ}, Instance p n m C T ε →
      let L := budgetLog n m T ε
      FiniteProgram Alternating (lab p T : Op n m g) ε (r L) .borrowed p T r L
        ⌊gateBound (r L) n m p T⌋₊ := by
  obtain ⟨r,⟨f⟩⟩ := (Maker.generators hg C).2.2.2
  refine ⟨guardedRate r,?_⟩
  intro n m p T ε hi
  let a := fun i => DyadicSample.ofFloor i ε
  obtain ⟨j,hj,_⟩ := terminating a hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  let y := f hi (witness p T) a j hj
  exact Maker.Circuit.finite (Maker.Low.circuit (guardedRate r) _
    (y.widen hi.time (Maker.rate_guard r hi (witness p T) a hj))) hi le_rfl

end CoulombDynamics.FinalTime
