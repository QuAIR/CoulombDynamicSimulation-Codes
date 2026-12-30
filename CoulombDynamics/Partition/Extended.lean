module

public import CoulombDynamics.Partition.Reindex

/-!
# Three calls on a batch with a spectator register
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Batch

open Matrix Schedule
open scoped Matrix.Norms.L2Operator Kronecker Classical

variable {α β γ ι κ : Type} [DecidableEq γ] (A : Batch ι κ) (e : β ≃ κ × γ) (f : α ≃ ι × γ)

def extend : Batch α β where
  input := pull e f A.input
  target := pull e f A.target
  call := pull e e A.call
  afterFirst := pull e e A.afterFirst
  beforeThird := pull e e A.beforeThird
  load i := A.load (e i).1

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype α] [Fintype ι] [DecidableEq β] [DecidableEq κ] in
theorem pull_gram (M : Matrix κ ι ℂ) (hm : Mᴴ * M = 1) :
    (pull e f M)ᴴ * pull e f M = 1 := by
  rw [← pull_star, ← pull_mul, hm, pull_one]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype γ] in
theorem pull_bypass (W : Matrix κ κ ℂ) (R : ℕ) :
    pull e e (bypass W A.load R) =
      bypass (pull e e W) (A.extend e f).load R := by
  ext x y
  rw [bypass_entry,pull_apply,bypass_entry]
  change _ = if R < A.load (e y).1 then _ else _
  split
  · exact congrArg (fun M : Matrix β β ℂ => M x y) (pull_one e)
  rfl

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
def invoke (R : ℕ) := bypass A.call A.load R

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype γ] in
theorem pull_invoke (R : ℕ) : pull e e (A.invoke R) = (A.extend e f).invoke R :=
  A.pull_bypass e f _ _

def execute (F I : ℕ) :=
  A.invoke F * (A.beforeThird * ((A.invoke I)ᴴ * (A.afterFirst * (A.invoke F * A.input))))

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem pull_execute (F I : ℕ) : pull e f (A.execute F I) = (A.extend e f).execute F I := by
  unfold execute
  rw [pull_mul e e f,pull_mul e e f,pull_mul e e f,pull_mul e e f,pull_mul e e f,pull_star,
    A.pull_invoke e f,A.pull_invoke e f]
  rfl

structure Coherent (B : Batch ι κ) : Prop where
  input : B.inputᴴ * B.input = 1
  afterFirst : B.afterFirstᴴ * B.afterFirst = 1
  beforeThird : B.beforeThirdᴴ * B.beforeThird = 1
  call : ∀ R, (B.invoke R)ᴴ * B.invoke R = 1

omit [Fintype α] in
theorem extend_coherent {a h w r : ℝ} {S : ℕ} (ha : A.Bounds a h w S r) :
    (A.extend e f).Coherent where
  input := pull_gram e f _ ha.input_gram
  afterFirst := pull_gram e e _ ha.first_gram
  beforeThird := pull_gram e e _ ha.third_gram
  call R := by
    rw [← pull_invoke]
    exact pull_gram e e _ (bypass_unitary _ _ _ ha.call_gram ha.preserves)

theorem execute_error (Q warm S : ℕ) [NeZero Q] (gs : List Item)
    (e : β ≃ Item.Joint gs × γ) (f : α ≃ Item.Data gs × γ)
    (hu : ∀ i, (Item.assemble (amplitude Q) gs).load i ≤ S)
    (hp : PreservesLoad (Item.assemble (amplitude Q) gs).call
      (Item.assemble (amplitude Q) gs).load) :
    let B := (Item.assemble (amplitude Q) gs).extend e f
    ‖B.execute (nextF Q warm S) (nextI Q warm S) - B.target‖ ≤
      ‖batchOutput Q warm S gs ⊗ₖ (1 : Matrix γ γ ℂ) -
        batchTarget Q gs ⊗ₖ (1 : Matrix γ γ ℂ)‖ := by
  dsimp only
  rw [← pull_execute,batchOutput_eq _ _ _ _ hu]
  rw [bypass_star _ _ _ hp]
  exact pull_error e f ((Item.assemble (amplitude Q) gs).execute _ _) _

end CoulombDynamics.Partition.Batch
