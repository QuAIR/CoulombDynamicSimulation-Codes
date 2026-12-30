module

public import CoulombDynamics.Uniform.Startup.Doubling

/-!
# First successful test of the accuracy samples
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Startup

open Machine

namespace Scan

def program : Unit → Expr Unit := fun _ => .binary .lt (.lit 4) (.get ())

def test (w : ℕ) (z : ℤ) :=
  tick program (Machine.width program w) (fun _ => z.toNat) ()

theorem correct {w : ℕ} {z : ℤ} (hz : z.natAbs ≤ 2^w) :
    test w z = if accepts z then 1 else 0 := by
  have hg : ∀ _i : Unit, z.toNat ≤ 2^w := fun _ => by omega
  rw [test,tick_eq program (x:=fun _ => z.toNat) hg]
  change (if 4 < z.toNat then (1:ℕ) else 0) = _
  simp only [accepts,decide_eq_true_eq]
  split <;> split <;> omega

def Into (w : ℕ) (f : ℕ → ℤ) (b : ℕ) :=
  test w (f b) = 1 ∧ ∀ i < b, test w (f i) = 0

theorem at_stop {w b : ℕ} {f : ℕ → ℤ}
    (hs : Stop f b) (hf : ∀ i ≤ b, (f i).natAbs ≤ 2^w) :
    Into w f b := by
  refine ⟨by rw [correct (hf b le_rfl),ite_eq_left hs.1],?_⟩
  intro i hi
  rw [correct (hf i hi.le),ite_eq_right (by rw [hs.2 i hi]; decide)]

end Scan

namespace Doubling

def Ends (R w k : ℕ) :=
  run R w k .again = 0 ∧ ∀ i < k, run R w i .again = 1

theorem unique {R w k l : ℕ} (hk : Ends R w k) (hl : Ends R w l) : k = l := by
  rcases lt_trichotomy k l with h|h|h
  · have := hl.2 k h
    rw [hk.1] at this
    contradiction
  · exact h
  have := hk.2 l h
  rw [hl.1] at this
  contradiction

theorem first {R w : ℕ} (hr : R ≤ 2^w) :
    ∃ k ≤ w, Ends R w k ∧ run R w k .index = Nat.clog 2 R := by
  obtain ⟨h₁,h₂,_,h₃⟩ := finish hr
  exact ⟨_,h₁,h₃,h₂⟩

end Doubling

end CoulombDynamics.Uniform.Startup
