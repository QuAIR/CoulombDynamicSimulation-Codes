module

public import CoulombDynamics.Endpoints.Owned
public import CoulombDynamics.Execution.NativeWord

/-!
# The same ordered physical word at the endpoint and at every return
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics

open Model

open Execution Fermion

variable {n m g w d : ℕ} {G ε : ℝ} {P : Parameters} {b : Picture} {gaps : List ℝ}
    {l : Returns.Run n m g w} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {q : DataProgram n m g w}

/-- The one word defining the native execution fixes the exact
sequence of tokens on the canonical physical wire numbers. -/
theorem FinalTime.Performs.nativeTrace (h : FinalTime.Performs S A ε G d q) :
    Native.Within (legal n m g (Fin w)) S A ε G q ∧
    (Native.circuit (Native.physical q)).nativeWord = q.map Native.instruction ∧
    ∀ t : DataProgram n m g w,
      (Native.circuit (Native.physical t)).nativeWord =
        (Native.circuit (Native.physical q)).nativeWord → t = q :=
  ⟨h.owned,Native.ordered q,fun _ => Native.reflects⟩

/-- The native circuit does not restart between cuts. The native word
for that prefix agrees token for token with the corresponding part
of the entire execution. Index zero and indices beyond the end are
included. -/
theorem Returns.RunSpec.nativeTrace (h : Returns.RunSpec P b ε gaps G l) (i : ℕ) :
    let p := Returns.Timeline.word (l.take i)
    let full := (Native.circuit (Native.physical l.word)).nativeWord
    Native.Within (legal n m g (Fin w)) Alternating (target b P (gaps.take i).sum) ε G p ∧
    full = l.word.map Native.instruction ∧
    (Native.circuit (Native.physical p)).nativeWord = full.take p.length ∧
    full.take p.length = p.map Native.instruction := by
  have eqn := congrArg Returns.Timeline.word (List.take_append_drop i l).symm
  rw [Returns.Timeline.word_append] at eqn
  have hpre := Native.ordered_prefix eqn
  exact ⟨h.owned i, Native.ordered _, hpre, hpre.symm.trans (Native.ordered _)⟩

end CoulombDynamics
