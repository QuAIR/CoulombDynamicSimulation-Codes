module

public import CoulombDynamics.Partition.DispatchDevices
public import CoulombDynamics.Partition.TemplateRows

/-!
# Physical states at each point of the load
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Execution Workspace ColorWord ControlWord
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 540000

variable {n m g N Q P S R w W k : ℕ} {J V σ : Type} {ξ T : ℝ}
  {A : Layout N S J V} {D : System n m g N w σ V}
  [Fintype J] [NeZero Q] (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (ha : A.Valid D Q P W ξ T)

def before (A : Layout N S J V) (D : System n m g N w σ V) (x : A.States D) (z : A.Names Q P)
    (R : ℕ) : Bits (Space N Q P S R w m g) :=
  Sum.elim (A.prepared D Q P (x,z)) (Sum.elim (A.requested D z hQ R) 0)

def filled (x : A.States D) (z : A.Names Q P) (R : ℕ) : Bits (Space N Q P S R w m g) :=
  let B := (A.splitAt z D hQ R).child hQ hξ ha
  Sum.elim (A.prepared D Q P (x,z)) (Sum.elim (A.consumed D z hQ R) (B.bare w m g))

def routed (R : ℕ) (u : A.Joint D Q P) : Bits (Space N Q P S R w m g) :=
  let F := A.splitAt u.2 D hQ R
  let B := F.child hQ hξ ha
  Sum.elim (Sum.elim (F.home D u.1) (A.flags u.2))
    (Sum.elim (A.consumed D u.2 hQ R) (B.write D (F.restrict D u.1)))

variable (e : Pads k S R) (x : A.States D) (z : A.Names Q P)

omit [Fintype J] [NeZero Q] in
theorem read_input (i : Fin S × Input N Q P w) :
    pad _ (Work Q S R w m g) (A.prepared D Q P (x,z)) (reader (.inl i)) = A.given D z i := by
  rcases i with ⟨i,h|a⟩
  · exact A.extract_header D x i h
  exact A.flags_key z i a

theorem write_moves (p : Plan N Q P S w)
    (hp : p.run (A.given D z) = A.requested D z hQ R) :
    (write (R := R) m g p).Moves (pad _ _ (A.prepared D Q P (x,z))) (before hQ A D x z R) := by
  apply Procedure.readInto_moves p reader _ _ (A.given D z) (read_input x z) (fun _ => rfl)
  · intro j
    exact (congrFun hp j).symm
  rintro (i|j|a) hj
  · rfl
  · exact False.elim (hj ⟨j,rfl⟩)
  rfl

theorem forms_moves (hr : R < 2^w) :
    (forms m g e N Q P w).Moves (before hQ A D x z R) (filled hQ hξ ha x z R) := by
  let F := A.splitAt z D hQ R
  refine Transit.moveStage_moves formPort e Fin.val Fin.val_injective (fun t => (Nat.succ_le_of_lt t.isLt).trans_lt hr)
    _ _ _ _ _ (F.form_match hQ hξ ha) _ _ ?_ ?_ ?_
  · funext i
    rcases i with ⟨i,a⟩|⟨i,b⟩|⟨j,c⟩ <;> rfl
  · funext i
    rcases i with ⟨i,a⟩|⟨i,b⟩|⟨j,c⟩ <;> rfl
  rintro (i|⟨j,a|b|c|d⟩|⟨j,g|g⟩) h
  · rfl
  · rfl
  · rfl
  · exact False.elim (h ⟨.inr (.inl (j,c)),rfl⟩)
  · rfl
  · exact False.elim (h ⟨.inr (.inr (j,g)),rfl⟩)
  rfl

theorem parcels_moves (hr : R < 2^w) :
    (parcels m g e N Q P w).Moves (filled hQ hξ ha x z R) (routed hQ hξ ha R (x,z)) := by
  let F := A.splitAt z D hQ R
  let B := F.child hQ hξ ha
  refine Transit.moveStage_moves parcelPort e Fin.val Fin.val_injective (fun t => (Nat.succ_le_of_lt t.isLt).trans_lt hr)
    _ _ _ _ _ (F.parcel_match hQ hξ ha x) _ _ ?_ ?_ ?_
  · funext i
    rcases i with ⟨i,a⟩|⟨i,b⟩|⟨j,c⟩
    · rfl
    · rfl
    exact congrFun (B.bare_parcel j) c
  · funext i
    rcases i with ⟨i,a⟩|⟨i,b⟩|⟨j,c⟩ <;> rfl
  rintro ((⟨i,a⟩|i)|t|⟨j,b⟩) h
  · apply F.home_rest D x i a
    rintro ⟨u,rfl⟩
    exact h ⟨.inr (.inl (i,u)),rfl⟩
  · rfl
  · rfl
  apply B.bare_rest D (F.restrict D x) j b
  rintro ⟨u,rfl⟩
  exact h ⟨.inr (.inr (j,u)),rfl⟩

theorem load_moves (p : Plan N Q P S w) (hr : R < 2^w)
    (hp : p.run (A.given D z) = A.requested D z hQ R) :
    (load m g p e).Moves (pad _ _ (A.prepared D Q P (x,z))) (routed hQ hξ ha R (x,z)) :=
  ((write_moves hQ x z p hp).serial (forms_moves hQ hξ ha e x z hr)).serial
    (parcels_moves hQ hξ ha e x z hr)

end CoulombDynamics.Partition.Window.Dispatch
