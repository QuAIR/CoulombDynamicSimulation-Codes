module

public import CoulombDynamics.Endpoints.Builder.Assembly

/-!
# Controlling the loop indices independently of the gate count
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Builder

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

variable {n m g b C Q a q : ℕ} {p : Parameters} {T ε : ℝ}
    {S : (Config n m g → ℂ) → Prop} {v : Mode} {f u y : Overhead}

def step (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta) (q C Q : ℕ)
    (S : (Config n m g → ℂ) → Prop) (v : Mode) (f u y : Overhead) :=
  Steps S (generator (z.table r h n m g q)) (z.span r h n m q)
    (v.frequency f Q n) (clockBits f Q) (segmentError u Q (r.records n))
    (v.storage n * u Q) ((n:ℝ)*u Q) (v.levels C n Q*u Q) (y Q)

/-- Count traversals separately from physical gates. An interval whose
action is empty still consumes one iteration of the clock loop. -/
def visits (v : Mode) (C : ℕ) (f : Overhead) (Q n m : ℕ) (p : Parameters) (T : ℝ) :=
  n + ⌊v.total (stageRate C f 1 Q) n m p T n⌋₊

theorem realized (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hi : Instance p n m C T ε) (hz : z.Used r h n m)
    (hs : Sector S) (hc : Enough a C f u) (ht : Tuned C a (budgetLog n m T ε) Q)
    (hb : b ≤ Q) (hq : 1 ≤ q) (hq' : q ≤ Q) (hl : step z r h q C Q S v f u y) :
    Scheduled S (z.evolution r h n m g q) (ε/16) (v.storage n*u Q)
      (v.total (stageRate C f u Q) n m p T n)
      ⌊v.total (stageRate C f u Q) n m p T (v.levels C n Q)⌋₊
      (visits v C f Q n m p T) (2*y Q+1) := by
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
  have h₄ : subdivisions (v.frequency f Q n) (z.span r h n m q)*n ≤ visits v C f Q n m p T := by
    apply le_trans _ (Nat.le_add_left _ _)
    apply Nat.le_floor
    rw [Nat.cast_mul]
    have hh := v.total_le f 1 hi' h₀ hi.time h₁ n
    rw [show (1:Overhead) Q = 1 from rfl,Nat.cast_one,mul_one] at hh
    exact hh
  exact Steps.finish hs (z.flow r h g hi' hi.cutoff hq) h₀ (v.frequency_pos f Q hi') h₂ h₃ hl hi' h₄
    (ht.total_error u _ (hc Q ht.start) hN hi.accuracy hacc
      (v.count_index f hi' hn h₀ hi.time htime h₁))
    (v.total_le f u hi' h₀ hi.time h₁ n)
    (v.depth_le f u hi' h₀ hi.time h₁ _)

theorem solve_sample (r : ScalarSample p T (roundingBits C (budgetLog n m T ε)))
    (hi : Instance p n m C T ε) (hs : Sector S) (hc : Enough a C f u)
    (ht : Tuned C a (budgetLog n m T ε) Q)
    (hl : GeneratedShort C Q p T ε S v f u y) :
    Scheduled S (lab p T) (3*ε/4) (v.storage n*u Q)
      (3*v.total (stageRate C f u Q) n m p T n+freeGates n m)
      (3*⌊v.total (stageRate C f u Q) n m p T (v.levels C n Q)⌋₊+
        Workspace.Free.axisCost m) (visits v C f Q n m p T) (work (2*y Q+1) m (roundingBits C (budgetLog n m T ε))) := by
  apply physical r (Nat.le_add_right _ _) hi.admissible hi.electrons hi.cutoff hi.time hi.accuracy hi.tol le_rfl
    (le_refl (frameOrder C (budgetLog n m T ε))) hs (v.total_nonneg _ _ _ _ hi.time _)
  intro h z hz
  exact realized z r h hi hz hs hc ht ht.bits (by unfold frameOrder; omega) ht.order (hl r h z hz)

end CoulombDynamics.FinalTime.Builder
