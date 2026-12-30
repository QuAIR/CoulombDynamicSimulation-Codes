module

public import CoulombDynamics.Endpoints.IntervalCost

/-!
# Closing the error and resource accounts for every used stage
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

variable {n m g b C L Q a q : ℕ} {p : Parameters} {T ε : ℝ}
    {S : (Config n m g → ℂ) → Prop} {v : Mode} {f u : Overhead}

structure Instance (p : Parameters) (n m C : ℕ) (T ε : ℝ) : Prop where
  admissible : p.Admissible n C
  electrons : 1 ≤ n
  cutoff : 1 ≤ m
  time : 0 ≤ T
  accuracy : 0 < ε
  tol : ε < 1/2

theorem Instance.le_one (h : Instance p n m C T ε) : ε ≤ 1 := by linarith [h.tol]

theorem Instance.scale (h : Instance p n m C T ε) :
    let B := (2:ℝ)^budgetLog n m T ε
    (n:ℝ) ≤ B ∧ (m:ℝ) ≤ B ∧ 1+T ≤ B ∧ 1 / ε ≤ B :=
  scale_bounds h.electrons h.cutoff h.time h.accuracy h.le_one

/-- This threshold is chosen once for the entire problem family. -/
def Enough (a C : ℕ) (f u : Overhead) :=
  ∀ Q : ℕ, a ≤ Q → (stageRate C f u Q : ℝ) ≤ Real.exp (Q/8)

theorem enough_exists (C : ℕ) (f u : Overhead) : ∃ a : ℕ, Enough a C f u := by
  obtain ⟨a,ha⟩ := (stageRate C f u).absorbed 8 (by decide)
  exact ⟨a,by simpa only [Enough,Nat.cast_ofNat] using ha⟩

theorem Stage.realized (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hi : Instance p n m C T ε) (hz : z.Used r h n m)
    (hs : Sector S) (hc : Enough a C f u) (ht : Tuned C a (budgetLog n m T ε) Q)
    (hb : b ≤ Q) (hq : 1 ≤ q) (hq' : q ≤ Q) (hl : z.localStep r h q C Q S v f u) :
    AtDepth S (z.evolution r h n m g q) (ε/16) (v.storage n*u Q)
      (v.total (stageRate C f u Q) n m p T n)
      ⌊v.total (stageRate C f u Q) n m p T (v.levels C n Q)⌋₊ := by
  obtain ⟨hn,hm,htime,hacc⟩ := hi.scale
  have hi' := hi.electrons
  have h₀ := z.nonneg r h n m q
  have h₁ := (z.le_duration r h hz q).trans (time_budget r hi.admissible hi'
    hi.cutoff hi.time hi.accuracy hi.le_one ht.index hq')
  have h₂ := (z.bounded r h hi.admissible hi' hn hm hi.time (by linarith) q).mono
    (scheduleBits_le ht hb hq')
  have h₃ := v.frequency_binary f hi' (hn.trans
    (pow_le_pow_right₀ (by norm_num) ht.index))
  have hN : r.records n ≤ 2^sizeBits C (budgetLog n m T ε) := by
    exact_mod_cast records_binary hn (r.records_bounds hi' hi.admissible).2
  exact hl.finish hs (z.flow r h g hi' hi.cutoff hq) h₀ (v.frequency_pos f Q hi') h₂ h₃
    (ht.total_error u _ (hc Q ht.start) hN hi.accuracy hacc
      (v.count_index f hi' hn h₀ hi.time htime h₁))
    (v.total_le f u hi' h₀ hi.time h₁ n)
    (v.depth_le f u hi' h₀ hi.time h₁ _)

theorem solve_sample (r : ScalarSample p T (roundingBits C (budgetLog n m T ε)))
    (hi : Instance p n m C T ε) (hs : Sector S) (hc : Enough a C f u)
    (ht : Tuned C a (budgetLog n m T ε) Q)
    (hl : ∀ h : 0 < r.beta, ∀ z : Stage, z.Used r h n m →
      z.localStep r h (frameOrder C (budgetLog n m T ε)) C Q S v f u) :
    AtDepth S (lab p T) (3*ε/4) (v.storage n*u Q)
      (3*v.total (stageRate C f u Q) n m p T n+freeGates n m)
      (3*⌊v.total (stageRate C f u Q) n m p T (v.levels C n Q)⌋₊+
        Workspace.Free.axisCost m) := by
  apply physical r hi.admissible hi.electrons hi.cutoff hi.time hi.accuracy hi.tol le_rfl
    (le_refl (frameOrder C (budgetLog n m T ε))) hs (v.total_nonneg _ _ _ _ hi.time _)
  intro h z hz
  exact z.realized r h hi hz hs hc ht ht.bits (by unfold frameOrder; omega) ht.order (hl h z hz)

end CoulombDynamics.FinalTime
