module

public import CoulombDynamics.Leaf.TransferFile

/-!
# Reconstructing the tagged direct scan

The clock guide is regenerated from the prepared source column.
The file supplies the evaluator between the forward scan and its
inverse. The output is a stream and is never flattened here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Direct

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Frame CoulombDynamics.Model
open CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay
set_option synthInstance.maxSize 2048

variable {n m g q b d s R Q a k L : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b} {y : Bank p.sources}

abbrev Emitted (n m g k : ℕ) :=
  Uniform.Stream (Execution.Tagged (Execution.Wires n (RecordWires m g) (Fin k)) k)

def labelsFrom (c : Guide z r n m q s R) (hy : y = slots r L) (hL : 2*r.records n ≤ 2^L)
    (A : RawScheme (Port z r n m g q d s R) a)
    (hc : Query.width (Fintype.card (c.workspace A)) d Q ≤ k)
    (hp : s+a+2+1 ≤ k) : Emitted n m g k :=
  ((c.circuitTag A y hy hL hc).widen hp).annotated.code

structure Replay (c : Guide z r n m q s R) (hy : y = slots r L)
    (hL : 2*r.records n ≤ 2^L) (g d Q j l v t u k lim : ℕ) (target : Emitted n m g k) where
  data : Timer.Delivery (Port z r n m g q d s R) q j l v t u s lim
  capacity : Query.width (Fintype.card (c.workspace data.read)) d Q ≤ k
  ink : s+Timer.width q j l v t u s+2+1 ≤ k
  same : labelsFrom c hy hL data.read capacity ink = target

namespace Replay
variable {j l v t u lim : ℕ} {target : Emitted n m g k}
  {c : Guide z r n m q s R} {hy : y = slots r L} {hL : 2*r.records n ≤ 2^L}

def ofArchive {A : RawScheme (Port z r n m g q d s R) (Timer.width q j l v t u s)}
    (x : Timer.Archive q j l v t u s A)
    (hb : Timer.File.expense (Fintype.card (Port z r n m g q d s R)) q j l v t u s ≤ lim)
    (hc : Query.width (Fintype.card (c.workspace A)) d Q ≤ k)
    (hp : s+Timer.width q j l v t u s+2+1 ≤ k)
    (he : labelsFrom c hy hL A hc hp = target) :
    Replay c hy hL g d Q j l v t u k lim target := by
  have hh : Query.width (Fintype.card (c.workspace (x.send hb).read)) d Q ≤ k :=
    by rw [Timer.Archive.read_send]; exact hc
  refine ⟨x.send hb,hh,hp,?_⟩
  simpa only [Timer.Archive.read_send] using he

def issue (x : Replay c hy hL g d Q j l v t u k lim target) :=
  labelsFrom c hy hL x.data.read x.capacity x.ink

theorem issue_eq (x : Replay c hy hL g d Q j l v t u k lim target) :
    x.issue = target := x.same

end Replay
end CoulombDynamics.Leaf.Direct
