module

public import CoulombDynamics.Partition.AddressCost

/-!
# Output-side polynomial for the complete per-row routing instruction
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch.Costs

open Workspace Workspace.Network Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

open Execution.Overhead

variable {H : ℕ}

def drawing (a b c d : Overhead) :=
  1+(1+(wordOp a c+collected 5 input (a+b+c+d+input)))

def templateFee : Overhead :=
  choice neededFee (drawing coordFee widthFee (selectFee coordFee) denFee) header header

def unaryFee : Overhead :=
  choice (admittedFee + readFee firstFee + 7) (tags+1) (tags+1) (tags+1)

def issueFee : Overhead := formFee + (parcelFee + (templateFee + unaryFee))

theorem drawing_bound {I : Type} [Fintype I] [DecidableEq I]
    {v l m d : WordNet I w} {r s t u : Overhead} (hw : w ≤ H)
    (hv : Size H v r) (hl : Size H l s) (hm : Size H m t) (hd : Size H d u) :
    Size H (draw v l m d) (drawing r s t u) := by
  let a := ![v,l,m,d,Natural.literal I w 0]
  have ha : ∀ i, Size H (a i) (r+s+t+u+input) := by
    intro i
    unfold Size at *
    change (a i).size ≤ r H + s H + t H + u H + H
    fin_cases i
    · change v.size ≤ _
      omega
    · change l.size ≤ _
      omega
    · change m.size ≤ _
      omega
    · change d.size ≤ _
      omega
    change (Natural.literal I w 0).size ≤ _
    rw [size_literal]
    omega
  have hx : Size H (fixed I 1) 1 := by rw [Size,size_fixed]; exact le_rfl
  have h₅ : Fintype.card (Fin 5) ≤ (5 : Overhead) H := (Fintype.card_fin _).le
  exact hx.join (hx.join ((Size.lt hw hv hm).join (Size.array a h₅ (cardWord hw) ha)))

namespace Room

variable (a : Room N Q P w H)
include a

theorem templateSize (R : ℕ) : Size H (template N Q P w R) templateFee :=
  (a.neededSize R).choose
    (drawing_bound a.storage a.subslotSize a.widthSize a.childrenSize a.newDenSize)
    (Size.blank 0 a.heads) a.heads

theorem unarySize (R : ℕ) : Size H (unary N Q P w R) unaryFee := by
  have hl : Fintype.card (Fin (innerCount Q+1)) ≤ (tags+1) H :=
    (Fintype.card_fin _).le.trans (Nat.succ_le_succ a.label)
  exact ((a.admittedSize R).both
    (a.bookSize.chain (first_cost a.storage) a.heads)).choose
      (show Size H (phaseTrack N Q P w) (tags+1) from Size.take _ hl) (Size.blank 0 hl) hl

theorem issueSize (R : ℕ) : Size H (issue N Q P w R) issueFee :=
  (a.formSize R).join ((a.parcelSize R).join ((a.templateSize R).join (a.unarySize R)))

end Room

end CoulombDynamics.Partition.Window.Dispatch.Costs
