module

public import CoulombDynamics.Endpoints.Maker.Delivery
public import CoulombDynamics.Endpoints.Maker.Sectors
public import CoulombDynamics.Endpoints.Builder.Certificate

/-!
# The public depths for the four generated circuits
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Fermion Workspace.Borrow

variable {n m g C c a L : ℕ} {p : Parameters} {T ε : ℝ} {r : Overhead}
    {S : (Config n m g → ℂ) → Prop}

def Output.fullCircuit (h : Output .full C r S p T ε L)
    (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    let j := L
    Circuit S (lab p T) ε (n*r j) .full p T r j
      ⌊(r j:ℝ)*budget n m p T*depthFactor C n j⌋₊ := by
  refine MarkedBuilt.mono h le_rfl le_rfl le_rfl (Nat.floor_mono ?_) le_rfl le_rfl
  simp only [Mode.total,show Mode.full.scans n = 1 from rfl,Nat.cast_one,mul_one]
  exact mul_le_mul_of_nonneg_left (levels_bound C hi.electrons ((budgetLog_min _ _ _ _).trans hL))
    (mul_nonneg (by positivity) (zero_le_one.trans (budget_ge _ _ _ hi.time)))

def Output.scanCircuit (h : Output .scan C r S p T ε L) :
    Circuit S (lab p T) ε (r L) .scan p T r L ⌊n*gateBound (r L) n m p T⌋₊ :=
  serial (MarkedBuilt.mono h le_rfl (by simp [Mode.storage]) le_rfl le_rfl le_rfl le_rfl)

def Low.circuit (r : Overhead) (L : ℕ) (h : Low S p T ε (r L)) :
    Circuit S (lab p T) ε (r L) .borrowed p T r L ⌊gateBound (r L) n m p T⌋₊ :=
  MarkedBuilt.mono h le_rfl le_rfl (by simp [Mode.scans]) le_rfl (by simp [Mode.scans]) le_rfl

theorem Pairs.steps (f : Pairs g C c r) : Builder.PairFamily g C c (guardedRate r) := by
  intro n m p T ε hi l hl pair
  let e := fun i => DyadicSample.ofFloor i ε
  obtain ⟨k,hk,_⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  exact ((f hi (witness p T) e k hk l hl pair).widen hi.time (rate_guard r hi (witness p T) e hk)).scheduled

theorem Fermions.steps (f : Fermions g C r) : Builder.FermionFamily g C (guardedRate r) := by
  intro n m p T ε hi
  let e := fun i => DyadicSample.ofFloor i ε
  obtain ⟨k,hk,_⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  exact ((f hi (witness p T) e k hk).widen hi.time (rate_guard r hi (witness p T) e hk)).scheduled

end CoulombDynamics.FinalTime.Maker
