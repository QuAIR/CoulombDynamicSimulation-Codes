module

public import CoulombDynamics.Leaf.TransferFile

/-!
# Reconstructing all labelled gates of a window

Only a numerical timer file survives as data. The final inverse,
reflections, control and padding are reconstructed by the same
operations used for the original window.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.WindowSpec

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Model CoulombDynamics.Partition
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g q w d s R Q a k : ℕ} {z : FinalTime.Stage}

def labelsFrom (hw : 0 < w) (A : RawScheme (Branch.WindowData.Port z n m g q w d s R) a)
    (hc : Fintype.card (Fin (Query.width (Fintype.card (workspace A)) d Q))+1 ≤ k)
    (hp : s+a+1+1+1 ≤ k) :
    List (Execution.Tagged (Window.Array w R m g ⊕ Fin k) k) :=
  ((Guard.dispatch_labelled (head m g R hw) (labelled A le_rfl) hc).mono hp).tags

structure Replay (z : FinalTime.Stage) (n m g q w d s R Q j l p t u k lim : ℕ)
    (hw : 0 < w) (target : List (Execution.Tagged (Window.Array w R m g ⊕ Fin k) k)) where
  data : Timer.Delivery (Branch.WindowData.Port z n m g q w d s R) q j l p t u s lim
  capacity : Fintype.card (Fin (Query.width (Fintype.card (workspace data.read)) d Q))+1 ≤ k
  ink : s+Timer.width q j l p t u s+1+1+1 ≤ k
  same : labelsFrom hw data.read capacity ink = target

namespace Replay
variable {j l p t u lim : ℕ} {hw : 0 < w}
    {target : List (Execution.Tagged (Window.Array w R m g ⊕ Fin k) k)}

def ofArchive {A : RawScheme (Branch.WindowData.Port z n m g q w d s R)
      (Timer.width q j l p t u s)}
    (x : Timer.Archive q j l p t u s A)
    (hb : Timer.File.expense (Fintype.card (Branch.WindowData.Port z n m g q w d s R))
      q j l p t u s ≤ lim)
    (hc : Fintype.card (Fin (Query.width (Fintype.card (workspace A)) d Q))+1 ≤ k)
    (hp : s+Timer.width q j l p t u s+1+1+1 ≤ k)
    (he : labelsFrom hw A hc hp = target) :
    Replay z n m g q w d s R Q j l p t u k lim hw target := by
  have hh : Fintype.card (Fin (Query.width (Fintype.card (workspace (x.send hb).read)) d Q))+1 ≤ k :=
    by rw [Timer.Archive.read_send]; exact hc
  refine ⟨x.send hb,hh,hp,?_⟩
  simpa only [Timer.Archive.read_send] using he

def issue (r : Replay z n m g q w d s R Q j l p t u k lim hw target) :=
  labelsFrom hw r.data.read r.capacity r.ink

theorem issue_eq (r : Replay z n m g q w d s R Q j l p t u k lim hw target) :
    r.issue = target := r.same

end Replay
end CoulombDynamics.Leaf.WindowSpec
