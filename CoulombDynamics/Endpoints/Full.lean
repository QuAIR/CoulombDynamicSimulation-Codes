module

public import CoulombDynamics.Endpoints.FullDrive
public import CoulombDynamics.Endpoints.Generated
public import CoulombDynamics.Endpoints.FullReady

/-!
# Closing the full-table branch from the two machine constructors
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Full

open Model Execution CoulombDynamics.Frame

open CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 2048

variable {g C : ℕ} {leaf u : Overhead}

theorem steps (hp : Leaf.PrintWindow leaf) (hd : Window.Printed leaf u) (hg : 1 ≤ g) (C : ℕ) :
    GeneratedLabelled g C .full treeFrequency (factor C g u) (scheduleRate C g u) := by
  intro n m p T ε hi Q a ht r h z _ t δ hx hδ hu hd'
  let q := frameOrder C (budgetLog n m T ε)
  let N := r.records n
  obtain ⟨hn,hm,hN⟩ := hi.indices r ht
  obtain ⟨hn₁,hn₂⟩ := r.records_bounds hi.electrons hi.admissible
  obtain ⟨_,hstep,hsmall⟩ := tree_short hi.electrons
    (show 4 ≤ Q by have := ht.ge; omega) hδ
  have hq : 32 ≤ q := by unfold q frameOrder; omega
  have hq₁ : 1 ≤ q := by omega
  have hclock : clockBits treeFrequency Q ≤ treeBits g Q := by rw [treeBits_eq]; omega
  obtain ⟨c,hsrc,hc,hr⟩ := ready hp z r h hi.electrons hi.cutoff hg hq ht.order ht.bits ht.ge
    hn hm hN hx hsmall (hu.mono hclock) (hd'.mono hclock)
  let j := (labelOrder r n).symm
  let D := system z r h hi.electrons hi.cutoff hg hq₁ t (rowBits Q)
  have hN₁ : 1 ≤ N := le_trans (by decide) hn₁
  have he := valid_system z r h hi.electrons hi.cutoff hg hq₁ hx Q (rowBits Q)
  have hc' := drive hd D j ht.ge ht.order hN₁ hN hm hx.span hstep he hsrc hc hr
  have hN' : n ≤ N := by
    unfold N ScalarSample.records
    rw [recordCount_eq]
    omega
  have ha := realize (C:=C) (fun _ => blank m hg) D j hN₁ hN' hn₂ hm
    (z.dense r h g hi.electrons hi.cutoff hq₁)
    (z.flow r h g hi.electrons hi.cutoff hq₁) (a:=t) rfl
    (single_system z r h hi.electrons hi.cutoff hg hq₁ t (rowBits Q)) hc'
  exact ha

theorem compile (hp : Leaf.PrintWindow leaf) (hd : Window.Printed leaf u) (hg : 1 ≤ g)
    (C : ℕ) : ∃ t : Overhead, AllInputs .full g C t :=
  (steps hp hd hg C).basic.compile

end CoulombDynamics.FinalTime.Full
