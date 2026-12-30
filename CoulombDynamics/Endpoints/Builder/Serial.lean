module

public import CoulombDynamics.Endpoints.Builder.Input
public import CoulombDynamics.Workspace.Borrow.Scheduled

/-!
# Serial execution in small workspace, including the small-system fallback
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Builder

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Workspace.Borrow

variable {n m g k C d w a b : ℕ} {p : Parameters} {T ε G : ℝ}
    {S S' : (Config n m g → ℂ) → Prop} {r s : Overhead}

theorem serial {A : Op n m g} (h : Scheduled S A ε w G d (volume n G) a) :
    Scheduled S A ε w G ⌊G⌋₊ (volume n G) a := by
  obtain ⟨q,hq,hg,_,hx⟩ := h
  exact ⟨q,hq,hg,(RunsIn.sequential q).weaken (Nat.le_floor hg),hx⟩

def LowSpace (S : (Config n m g → ℂ) → Prop) (p : Parameters) (T ε : ℝ) (a : ℕ) : Prop :=
  let G := gateBound a n m p T
  Scheduled S (lab p T) (3*ε/4) a G ⌊G⌋₊ (volume n G) a

theorem LowSpace.mono (h : LowSpace S p T ε a) (ht : 0 ≤ T) (ha : a ≤ b) :
    LowSpace S p T ε b := by
  have hg := gateBound_mono (P:=p) (n:=n) (m:=m) ha ht
  exact Scheduled.mono h le_rfl ha hg (Nat.floor_mono hg) (volume_mono _ hg) ha

theorem LowSpace.restrict (h : LowSpace S p T ε a) (hs : ∀ ψ, S' ψ → S ψ) :
    LowSpace S' p T ε a := Scheduled.restrict h hs

theorem LowSpace.basic (h : LowSpace S p T ε a) :
    ImplementsWithin S (lab p T) (3*ε/4) a (gateBound a n m p T) := (Scheduled.depth h).serial

theorem via_donors (e : Pairing n k)
    (h : Output .borrowed C r (Paired (donors n k (pairing_bound e)) (α:=Record m g)) p T ε) :
    LowSpace (Paired e : (Config n m g → ℂ) → Prop) p T ε (r (budgetLog n m T ε)) := by
  simp only [Output,Mode.storage,Mode.scans,reduceCtorEq,ite_false,Nat.cast_one,one_mul] at h
  exact serial (Listing.scheduled_all_pairs (pairing_bound e) h e)

theorem LabelledFamily.fallback (h : LabelledFamily .scan g C r)
    (hi : Instance p n m C T ε) (hs : n ≤ s (budgetLog n m T ε)) :
    LowSpace S p T ε (((s+1)*r) (budgetLog n m T ε)) := by
  have hh := h n m p T ε hi
  simp only [Output,Mode.storage,Mode.scans,reduceCtorEq,ite_false,ite_true,one_mul] at hh
  let L := budgetLog n m T ε
  have hw : r L ≤ ((s+1)*r) L := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hg : n*gateBound (r L) n m p T ≤ gateBound (((s+1)*r) L) n m p T := by
    rw [Overhead.times_eval,gateBound,gateBound,Nat.cast_mul,← mul_assoc,← mul_assoc]
    have h₁ : (n:ℝ) ≤ (↑((s+1) L):ℝ) := by exact_mod_cast (hs.trans (Nat.le_succ _))
    have := rate_nonneg n m p
    have := hi.time
    gcongr
  exact serial (((Scheduled.restrict hh (S':=S) (fun _ _ => trivial))).mono
    le_rfl hw hg le_rfl (volume_mono _ hg) hw)

end CoulombDynamics.FinalTime.Builder
