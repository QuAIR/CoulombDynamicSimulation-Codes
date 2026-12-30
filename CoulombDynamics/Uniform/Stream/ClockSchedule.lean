module

public import CoulombDynamics.Uniform.Stream.ClockPrefixRun

/-!
# Time access for an externally supplied sequence of gaps

The same laboratory routine is valid for every interval of the
horizon and for either output picture. The reader accepts any valid
dyadic delay answers, including different answers for equal delays.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder Returns Returns.Streaming
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)

variable {n m g C L a K : ℕ} {P : Parameters} {T ε δ : ℝ} {r : Overhead}

def Handles (P : Parameters) (T ε : ℝ) (K : ℕ) (r : Overhead) (L : ℕ)
    (F : Body (Register n m g (r L))) :=
  ∀ h, 0 < h → h ≤ T → ∀ i, Suitable P h (ε/2/K) r L (F h i)

theorem pass_le (hi : FinalTime.Instance P n m C T ε) (hk : 1 ≤ K) (hk' : K ≤ 2^a)
    (hL : outputLog n m T (ε/2) K ≤ L) (F : Body (Register n m g (r L)))
    (hF : Handles P T ε K r L F) (f : DyadicSample (L+7) (physicalPrefactor P))
    (mode : Picture) (items : List (Item (L+7) a))
    (ht : elapsed items = T) (hK : items.length = K) :
    ∃ l : Run n m g (r L),
      Executed (driver n g hi.cutoff L a r f.code mode) F P mode ε items l := by
  have he := hi.accuracy
  have he' := hi.tol
  have hlog := (outputLog_sufficient n m hi.time (by linarith : 0 < ε/2) hk).trans hL
  obtain ⟨hd,hd'⟩ := per_cut hk (by linarith : 0 < ε/2) (by linarith)
  have hL' : budgetLog n m T ε ≤ L := (log_mono n m hi.time le_rfl
    (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ ε)).trans (by unfold outputLog at hL; omega)
  have hT : T ≤ 2^L := (le_trans (by linarith : T ≤ 1+T) hi.scale.2.2.1).trans
    (pow_le_pow_right₀ (by norm_num) hL')
  obtain ⟨l,h⟩ := ledger (r:=r) hi.electrons hi.cutoff hi.admissible hd hd' hlog hT f
    mode F hF items (by rw [zero_add,ht]) (k:=0) (by simpa [hK]) (start _)
  rw [← hK] at h
  exact ⟨l,h.executed_le (by rwa [ht]) (by rwa [hK]) (by rw [ht,hK]; exact hL)⟩

theorem pass (hi : FinalTime.Instance P n m C T ε) (hk : 1 ≤ K) (hk' : K ≤ 2^a)
    (hL : L = outputLog n m T (ε/2) K) (F : Body (Register n m g (r L)))
    (hF : Handles P T ε K r L F) (f : DyadicSample (L+7) (physicalPrefactor P))
    (mode : Picture) (items : List (Item (L+7) a))
    (ht : elapsed items = T) (hK : items.length = K) :
    ∃ l : Run n m g (r L),
      Executed (driver n g hi.cutoff L a r f.code mode) F P mode ε items l :=
  pass_le hi hk hk' hL.ge F hF f mode items ht hK

theorem precision (hi : FinalTime.Instance P n m C T ε)
    (hL : L = outputLog n m T (ε/2) K) (ha : a = Nat.clog 2 K) :
    K ≤ 2^a ∧ a ≤ L ∧ T ≤ 2^L ∧
    (L+7)+a+1 ≤ 2*L+8 ∧ space (clockWidth L (L+7) a) ≤ fixed*(3*L+10) := by
  have he := hi.accuracy
  have hL' : budgetLog n m T ε ≤ L := (log_mono n m hi.time le_rfl
    (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ ε)).trans (by rw [hL]; unfold outputLog; omega)
  have hT : T ≤ 2^L := (le_trans (by linarith : T ≤ 1+T) hi.scale.2.2.1).trans
    (pow_le_pow_right₀ (by norm_num) hL')
  have ha' : a ≤ L := by rw [ha,hL]; unfold outputLog; omega
  refine ⟨by rw [ha]; exact Nat.le_pow_clog (by decide) _,ha',hT,by omega,?_⟩
  exact (clock_cost K L (L+7) a).2.trans (Nat.mul_le_mul_left _ (by omega))

theorem source (F : Body (Register n m g (r L))) (items : List (Item (L+7) a))
    (ht : elapsed items = T) (hs : ∀ h, 0 < h → h ≤ T → ∀ i, Program.Printable (r L) (F h i).emit) :
    Approved (r L) F items := by
  intro v hv
  refine hs v.delay v.positive ?_ v.selector
  rw [← ht]
  obtain ⟨u,w,he⟩ := List.append_of_mem hv
  have hh : elapsed items = elapsed u + (v.delay + elapsed w) := by simp [he,elapsed]
  linarith [elapsed_nonneg u,elapsed_nonneg w]

end CoulombDynamics.Uniform.Clock
