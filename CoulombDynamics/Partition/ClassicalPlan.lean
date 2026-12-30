module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.PhaseOutput

/-!
# The complete classical network for a ragged recursive call
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Workspace Workspace.Network Workspace.Routing Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

def issue (N Q P w R : ℕ) : Network (Ticket N Q P w) (Output Q w) :=
  (formAddress N Q P w R).fork ((parcelAddress N Q P w R).fork
    ((template N Q P w R).fork (unary N Q P w R)))

def plan [NeZero S] (N Q P w R : ℕ) (hn : S ≤ 2^k) : Plan N Q P S w :=
  applyRows (desk N Q P w hn) (issue N Q P w R)

theorem line_zero (Q w : ℕ) : line (Q := Q) w 0 0 0 0 = 0 := by
  unfold line
  rw [digits_zero]
  funext i
  rcases i with i|i|i|i <;> rfl

theorem issue_off {y : Bits (Ticket N Q P w)} (hb : (book N Q P w).run y = 0) :
    (issue N Q P w R).run y = 0 := by
  have hc : (invoke N Q P w R).run y () *
      ((book N Q P w).thenNet (Read.used w)).run y () ≠ 1 :=
    fun he => invoke_off hb ((bit_and _ _).mp he).1
  rw [issue,run_fork,run_fork,run_fork,formAddress,run_mux,ite_eq_right (needed_off hb),
    parcelAddress,run_mux,run_times,ite_eq_right hc,template,run_mux,ite_eq_right (needed_off hb),
    unary,run_mux,ite_eq_right (phaseFlag_off hb)]
  exact line_zero Q w

variable [NeZero S] (hn : S ≤ 2^k)

theorem plan_zero (N Q P w R : ℕ) (hn : S ≤ 2^k) : (plan N Q P w R hn).run 0 = 0 := by
  funext d
  rcases d with ⟨i,a⟩
  have hb : (book N Q P w).run (get ((desk N Q P w hn).run 0) i) = 0 :=
    (desk_header hn 0 i).trans rfl
  exact congrFun (issue_off (R := R) hb) a

variable [NeZero Q] [Fintype J]
  (A : Layout N S J V) (D : System n m g N w σ V) (z : A.Names Q P)
  (h : Widths N Q w) (hs : S < 2^w) (hr : R < 2^w)

include hs hr in
theorem plan_run : (plan N Q P w R hn).run (A.given D z) = A.requested D z h.four R := by
  let F := A.splitAt z D h.four R
  let x := (desk N Q P w hn).run (A.given D z)
  suffices he : ∀ i, (issue N Q P w R).run (get x i) =
      line (Q := Q) w (F.formCodes i) (F.parcelCodes i) (F.sketches w i) (get (A.phaseBits z R) i) by
    funext d
    exact congrFun (he d.1) d.2
  intro i
  rcases A.cells.cases_row i with hi|⟨j,q,rfl⟩
  · have hb : (book N Q P w).run (get x i) = 0 :=
      (desk_header hn (A.given D z) i).trans (get_gap A D z hi)
    rw [issue_off hb, Split.formCodes, Split.parcelCodes, Split.sketches,
      A.cells.tabulate_gap _ _ hi, A.cells.tabulate_gap _ _ hi, A.cells.tabulate_gap _ _ hi,
      phase_gap A z hi,line_zero]
  have hy : Ready A D z h j q (get x (A.cells.atRow j q)) := desk_ready hn A D z h j q
  rw [issue,run_fork,run_fork,run_fork,hy.formAddress_eq hs hr,hy.parcelAddress_eq hs hr,
    hy.template_eq hs hr,hy.unary_eq hs hr,Split.formCodes,Split.parcelCodes,Split.sketches,
    A.cells.tabulate_row,A.cells.tabulate_row,A.cells.tabulate_row]
  rfl

end CoulombDynamics.Partition.Window.Dispatch
