module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.PrintColor
public import CoulombDynamics.Workspace.Borrow.Top
public import CoulombDynamics.Uniform.Coefficients.Printable

/-!
# Printable pulse bounds for the full borrowed program

The local height-three bound is absorbed in the outer signal
preparation budget. The width of the child description is preserved
through all forward, inverse and relabelled calls.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open CoulombDynamics.Frame (GeneratorTable)
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1200000

variable {n m g Q B K q c : ℕ} {A : Type} [DecidableEq A]

theorem amplify_printable {S : Type} [Fintype S] [Address S] [DecidableEq S] (hB : 2 ≤ B)
    (hK : 0 < K) {p : SeedProgram n m g A S K} (hp : Program.Printable c p) :
    Program.Printable (max c (SignalPlan.outerWidth B K)) (amplify hB hK p) :=
  (SignalPlan.outer_circuit_printable hB hK (u:=bundle n m g A S K p)
    (hp.onWires _)).onWires _

theorem run_printable [NeZero B] (D : Seed.BinaryField) (hQ : 4 ≤ Q) (hB : 64 ≤ B)
    (f : Plan D Q B q n m g A) (h : ∀ i j, Program.Printable c (f i j)) :
    Program.Printable (max c (SignalPlan.outerWidth B (innerCount Q))) (run D hQ hB f) := by
  unfold run
  apply amplify_printable
  unfold paletteCode series
  apply Program.Printable.flatMap
  intro i
  exact Program.Printable.flatMap _ (h i)

variable {S w a h : ℕ} {σ : Type} [Fintype σ] [Address σ] [DecidableEq σ]
    {F : GeneratorTable n m g σ} {T u d : ℝ} [NeZero S] [NeZero B]
    (hf : Packable q T F) (hu : 0 ≤ u) (hd : u+d ≤ T)
    (order : σ ≃ Fin (Fintype.card σ)) (src : σ → Bits (Window.Position w))
    (blank : Model.Record m g)
    (D : Seed.BinaryField) (z : Packed n σ → D.carrier) (hQ : 4 ≤ Q) (hB : 64 ≤ B)
    (hm : 1 ≤ m) (hS : S ≤ n/2) (hh : h ≤ n/2) (hs : h+S ≤ n/2)
    (hp : borrowSize D Q q B w m g S a ≤ h)
    {p : Program (Window.Array S w m g ⊕ Fin a)} (hq : Program.Printable c p)

include hq in
theorem top_width :
    Program.Printable (max c (SignalPlan.outerWidth B (innerCount Q)))
      (top hf hu hd order src blank D z hQ hB hm hS hh hs hp p) := by
  unfold top
  have h₀ := hq.mono (le_max_left c (SignalPlan.outerWidth B (innerCount Q)))
  have h₁ : 3 ≤ max c (SignalPlan.outerWidth B (innerCount Q)) :=
    (Nat.le_add_left 3 _).trans (le_max_right _ _)
  have hx := run_printable D hQ hB _
    (((hf.shift hu hd).data order src blank).plan_printable D hB z hm hS hh hs hp h₁ h₀)
  exact hx.mono (max_le le_rfl (le_max_right _ _))

include hq in
theorem top_printable :
    Program.Printable (max c (max 16 (SignalPlan.outerWidth B (innerCount Q))))
      (top hf hu hd order src blank D z hQ hB hm hS hh hs hp p) :=
  (top_width hf hu hd order src blank D z hQ hB hm hS hh hs hp hq).mono
    (max_le_max le_rfl (le_max_right _ _))

end CoulombDynamics.Workspace.Borrow
