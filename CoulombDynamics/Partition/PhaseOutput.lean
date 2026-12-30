module

public import CoulombDynamics.Partition.Draw

/-!
# Unary sign words for the global capacity branch
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Workspace Workspace.Network Workspace.Routing Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

def phaseFlag (N Q P w R : ℕ) :=
  (admitted N Q P w R).times ((book N Q P w).thenNet (Read.first w))

def phaseTrack (N Q P w : ℕ) : Network (Ticket N Q P w) (Fin (innerCount Q+1)) :=
  Network.route fun j => .inl (.inr (.inl (.inl (.inr j))))

def unary (N Q P w R : ℕ) := mux (phaseFlag N Q P w R) (phaseTrack N Q P w) (constant _ 0)

theorem phaseFlag_off {y : Bits (Ticket N Q P w)} (hb : (book N Q P w).run y = 0) :
    (phaseFlag N Q P w R).run y () ≠ 1 := by
  rw [phaseFlag,run_times,ne_eq,bit_and]
  exact fun e => admitted_off hb e.1

variable (A : Layout N S J V) (z : A.Names Q P) (j : J) (q : Fin (A.len j))

theorem in_socket :
    A.cells.atRow j q ∈ Set.range (A.socket Q) ↔ (A.span j).internal N Q ∧ q.val = 0 := by
  constructor
  · rintro ⟨⟨k,hk⟩,he⟩
    change A.cells.head k = A.cells.atRow j q at he
    have hi := A.cells.head_inside k
    rw [he] at hi
    have : k = j := A.cells.eq_of_inside hi (A.cells.row_inside j q)
    subst k
    refine ⟨hk,?_⟩
    have hu : A.cells.start j = A.cells.start j + q.val := congrArg Fin.val he
    omega
  rintro ⟨hj,hq⟩
  exact ⟨⟨j,hj⟩,Fin.ext (show A.cells.start j = A.cells.start j + q.val by omega)⟩

variable [Fintype J]

theorem phase_gap {i : Fin S} (hi : A.cells.gap i) : get (A.phaseBits z R) i = 0 := by
  have he : i ∉ Set.range (A.socket Q) := by
    rintro ⟨u,rfl⟩
    exact hi _ (A.cells.head_inside u.val)
  exact Bank.patch_off _ _ he

theorem phase_at (hj : (A.span j).internal N Q) (hq : q.val = 0) :
    get (A.phaseBits z R) (A.cells.atRow j q) = marked (A.good z R) (A.atGroup z j) := by
  have he : A.cells.atRow j q = A.socket Q ⟨j,hj⟩ :=
    Fin.ext (show A.cells.start j + q.val = A.cells.start j by omega)
  rw [he,Layout.atGroup,dite_eq_left hj]
  exact Bank.patch_at _ _ _

namespace Ready

variable [NeZero Q]
  {A : Layout N S J V} {D : System n m g N w σ V} {z : A.Names Q P}
  {h : Widths N Q w} {j : J} {q : Fin (A.len j)} {y : Bits (Ticket N Q P w)}
  (u : Ready A D z h j q y)

include u

theorem label_at (hj : (A.span j).internal N Q) :
    (phaseTrack N Q P w).run y = Wall.label (innerCount Q) (A.atGroup z j).1.2 := by
  change ControlWord.label ((keyPort N Q P w).run ((source N Q P w).run y)) = _
  rw [u.entry,cardAt,keyPort,run_right,signature_key A z j hj]
  exact (key_parts _).2.1

theorem phaseFlag_iff (hs : S < 2^w) (hr : R < 2^w) :
    (phaseFlag N Q P w R).run y () = 1 ↔ (A.good z R ∧ A.awake z j) ∧ q.val = 0 := by
  rw [phaseFlag,run_times,bit_and,u.admitted_iff hs hr,run_thenNet,u.header,
    (A.readout D h.capacity j q).first]

theorem unary_eq (hs : S < 2^w) (hr : R < 2^w) :
    (unary N Q P w R).run y = get (A.phaseBits z R) (A.cells.atRow j q) := by
  rw [unary,run_mux]
  by_cases hq : (A.span j).internal N Q ∧ q.val = 0
  · rw [phase_at A z j q hq.1 hq.2,u.label_at hq.1,marked]
    simp only [u.phaseFlag_iff hs hr,hq.2,and_true,Layout.awake,hq.1,true_and]
    rfl
  have hn : (phaseFlag N Q P w R).run y () ≠ 1 := by
    intro he
    obtain ⟨⟨_,hb⟩,hc⟩ := (u.phaseFlag_iff hs hr).mp he
    exact hq ⟨hb.1,hc⟩
  rw [ite_eq_right hn]
  exact (Bank.patch_off _ _ (mt (in_socket A j q).mp hq)).symm

end Ready

end CoulombDynamics.Partition.Window.Dispatch
