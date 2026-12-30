module

public import CoulombDynamics.Endpoints.Maker.Input
public import CoulombDynamics.Endpoints.Builder.Pairs
public import CoulombDynamics.Workspace.Borrow.MarkedLines

/-!
# Pair-address translation and the small-system fallback
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Builder

open Fermion Workspace.Borrow

variable {n m g k C d w a b L : ℕ} {p : Parameters} {T ε G : ℝ}
    {S S' : (Config n m g → ℂ) → Prop} {r s : Overhead}

noncomputable def serial {A : Op n m g} (h : MarkedBuilt S A ε w G d (volume n G) a) :
    MarkedBuilt S A ε w G ⌊G⌋₊ (volume n G) a :=
  ⟨{ h.base with depth := (RunsIn.sequential _).weaken (Nat.le_floor h.base.length) },h.marked⟩

def Low (S : (Config n m g → ℂ) → Prop) (p : Parameters) (T ε : ℝ) (a : ℕ) : Type :=
  let G := gateBound a n m p T
  MarkedBuilt S (lab p T) (3*ε/4) a G ⌊G⌋₊ (volume n G) a

noncomputable def Low.widen (h : Low S p T ε a) (ht : 0 ≤ T) (ha : a ≤ b) :
    Low S p T ε b := by
  have hg := gateBound_mono (P:=p) (n:=n) (m:=m) ha ht
  exact MarkedBuilt.mono h le_rfl ha hg (Nat.floor_mono hg) (volume_mono _ hg) ha

noncomputable def Low.narrow (h : Low S p T ε a) (hs : ∀ ψ, S' ψ → S ψ) :
    Low S' p T ε a := MarkedBuilt.restrict h hs

theorem Low.scheduled (h : Low S p T ε a) : LowSpace S p T ε a :=
  h.base.scheduled

noncomputable def viaDonors (e : Pairing n k) (hn : n ≤ 2^b)
    (h : Output .borrowed C r (Paired (donors n k (pairing_bound e)) (α:=Record m g))
      p T ε L) :
    Low (Paired e : (Config n m g → ℂ) → Prop) p T ε (r L) := by
  exact serial (Listing.InPlace.marked_pairs e hn (MarkedBuilt.mono h le_rfl
    (by simp [Mode.storage]) (by simp [Mode.scans]) le_rfl (by simp [Mode.scans]) le_rfl))

noncomputable def fallback (h : Output .scan C r (Labelled (g:=g) (n:=n) (m:=m)) p T ε
    L) (hi : Instance p n m C T ε) (hs : n ≤ s L) :
    Low S p T ε (((s+1)*r) L) := by
  have hw : r L ≤ ((s+1)*r) L := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hg : n*gateBound (r L) n m p T ≤ gateBound (((s+1)*r) L) n m p T := by
    rw [Overhead.times_eval,gateBound,gateBound,Nat.cast_mul,← mul_assoc,← mul_assoc]
    have h₁ : (n:ℝ) ≤ (↑((s+1) L):ℝ) := by exact_mod_cast (hs.trans (Nat.le_succ _))
    have := rate_nonneg n m p
    have := hi.time
    gcongr
  have h₁ : Mode.storage .scan n * r L ≤ ((s+1)*r) L := by simpa [Mode.storage] using hw
  have h₂ : Mode.scans .scan n * gateBound (r L) n m p T ≤
      gateBound (((s+1)*r) L) n m p T := hg
  exact serial ((MarkedBuilt.restrict h (S':=S) (fun _ _ => trivial)).mono
    le_rfl h₁ h₂ le_rfl (volume_mono _ h₂) hw)

end CoulombDynamics.FinalTime.Maker
