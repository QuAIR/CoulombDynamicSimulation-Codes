module

public import CoulombDynamics.Endpoints.Maker.Drive
public import CoulombDynamics.Endpoints.Maker.Input

/-!
# An addressed generator for the full table
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Full CoulombDynamics.Partition
open scoped Classical

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000

variable {n m g C a L Q : ℕ} {p : Parameters} {T ε : ℝ} {leaf : Overhead}

def fullCalls (hp : Leaf.LabelWindowFactory leaf) (hg : 1 ≤ g)
    (hi : Instance p n m C T ε) (hL : budgetLog n m T ε = L)
    (ht : Tuned C a L Q) (r : ScalarSample p T (roundingBits C L)) :
    let v := Window.Driver.printBudget leaf
    Calls r (frameOrder C L) C Q (Labelled (n:=n) (m:=m) (g:=g))
      .full treeFrequency (factor C g v) (scheduleRate C g v) := by
  intro v h z _ t δ hx hδ hu hd'
  let q := frameOrder C L
  let N := r.records n
  obtain ⟨hn,hm,hN⟩ := hi.indices r (Q:=Q) (a:=a) (by rwa [hL])
  obtain ⟨hn₁,hn₂⟩ := r.records_bounds hi.electrons hi.admissible
  obtain ⟨_,hstep,hsmall⟩ := tree_short hi.electrons
    (show 4 ≤ Q by have := ht.ge; omega) hδ
  have hq : 32 ≤ q := by unfold q frameOrder; omega
  have hq₁ : 1 ≤ q := by omega
  have hclock : clockBits treeFrequency Q ≤ treeBits g Q := by rw [treeBits_eq]; omega
  let j := (labelOrder r n).symm
  let D := system z r h hi.electrons hi.cutoff hg hq₁ t.value (rowBits Q)
  have hN₁ : 1 ≤ N := le_trans (by decide) hn₁
  let x := makePlan hp z r h hi.electrons hi.cutoff hg hq ht.order ht.bits ht.ge
    hn hm hN hN₁ hx hsmall hstep (hu.mono hclock) (hd'.mono hclock)
  have hN' : n ≤ N := by
    unfold N ScalarSample.records
    rw [recordCount_eq]
    omega
  exact realizePlan (C:=C) hg D j hN₁ hN' hn₂ hm
    (z.dense r h g hi.electrons hi.cutoff hq₁)
    (z.flow r h g hi.electrons hi.cutoff hq₁) (a:=t.value) rfl
    (single_system z r h hi.electrons hi.cutoff hg hq₁ t.value (rowBits Q)) x

def full (hp : Leaf.LabelWindowFactory leaf) (hg : 1 ≤ g)
    (hc : Enough a C treeFrequency (factor C g (Window.Driver.printBudget leaf))) :
    let v := Window.Driver.printBudget leaf
    All g C .full (Builder.price C a treeFrequency
      (factor C g v) (scheduleRate C g v)) := by
  intro v n m p T ε hi s e k hk
  apply fromAnswers hi Sector.all s e hk hc
  intro L δ hδ hL
  exact fullCalls hp hg hδ hL (resolution_tuned C a L) (s.sample (roundingBits C L))

end CoulombDynamics.FinalTime.Maker
