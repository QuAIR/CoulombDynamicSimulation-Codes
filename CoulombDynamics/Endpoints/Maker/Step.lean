module

public import CoulombDynamics.Endpoints.Maker.Physical
public import CoulombDynamics.Endpoints.Builder.Step

/-!
# From sampled inputs to the actual final-time circuit
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Builder

variable {n m g b C Q a q : ℕ} {p : Parameters} {T ε : ℝ}
    {S : (Config n m g → ℂ) → Prop} {v : Mode} {f u y : Overhead}

def step (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta) (q C Q : ℕ)
    (S : (Config n m g → ℂ) → Prop) (v : Mode) (f u y : Overhead) :=
  Loop S (generator (z.table r h n m g q)) (z.span r h n m q)
    (v.frequency f Q n) (clockBits f Q) (segmentError u Q (r.records n))
    (v.storage n * u Q) ((n:ℝ)*u Q) (v.levels C n Q*u Q) (y Q)

def realized (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hi : Instance p n m C T ε) (hz : z.Used r h n m)
    (hs : Sector S) (hc : Enough a C f u) (ht : Tuned C a (budgetLog n m T ε) Q)
    (hb : b ≤ Q) (hq : 1 ≤ q) (hq' : q ≤ Q) (hl : step z r h q C Q S v f u y) :
    Execution.MarkedBuilt S (z.evolution r h n m g q) (ε/16) (v.storage n*u Q)
      (v.total (stageRate C f u Q) n m p T n)
      ⌊v.total (stageRate C f u Q) n m p T (v.levels C n Q)⌋₊
      (visits v C f Q n m p T) (2*y Q+1) := by
  have hn := hi.scale.1
  have hm := hi.scale.2.1
  have htime := hi.scale.2.2.1
  have hacc := hi.scale.2.2.2
  have hi' := hi.electrons
  have h₀ := z.nonneg r h n m q
  have h₁ := (z.le_duration r h hz q).trans (time_budget r hi.admissible hi'
    hi.cutoff hi.time hi.accuracy hi.le_one ht.index hq')
  have h₂ := (duration_fits z r hi.admissible hi' hn hm hi.time (by linarith) q).mono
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
  exact (Loop.run hs (z.flow r h g hi' hi.cutoff hq) h₀ (v.frequency_pos f Q hi') _ h₂
    (duration_value z r h n m q) h₃ hl hi' h₄).mono
    (ht.total_error u _ (hc Q ht.start) hN hi.accuracy hacc
      (v.count_index f hi' hn h₀ hi.time htime h₁))
    le_rfl (v.total_le f u hi' h₀ hi.time h₁ n)
    (v.depth_le f u hi' h₀ hi.time h₁ _) le_rfl le_rfl

def Calls (r : ScalarSample p T b) (q C Q : ℕ)
    (S : (Config n m g → ℂ) → Prop) (v : Mode) (f u y : Overhead) : Type :=
  ∀ h : 0 < r.beta, ∀ z : Stage, z.Used r h n m → step z r h q C Q S v f u y

def solve_sample {L : ℕ} (r : ScalarSample p T (roundingBits C L))
    (hi : Instance p n m C T ε) (hs : Sector S) (hc : Enough a C f u)
    (hL : budgetLog n m T ε = L) (ht : Tuned C a L Q)
    (hl : Calls r (frameOrder C L) C Q S v f u y) :
    Execution.MarkedBuilt S (lab p T) (3*ε/4) (v.storage n*u Q)
      (3*v.total (stageRate C f u Q) n m p T n+freeGates n m)
      (3*⌊v.total (stageRate C f u Q) n m p T (v.levels C n Q)⌋₊+
        Workspace.Free.axisCost m) (visits v C f Q n m p T)
      (work (2*y Q+1) m (roundingBits C L)) := by
  apply Maker.physical r (Nat.le_add_right _ _) hi.admissible hi.electrons hi.cutoff hi.time hi.accuracy hi.tol
    (by rw [hL]) (show frameOrder C (budgetLog n m T ε) ≤ frameOrder C L by rw [hL]) hs (v.total_nonneg _ _ _ _ hi.time _)
  intro h z hz
  exact realized z r h hi hz hs hc (by rwa [hL]) ht.bits (by unfold frameOrder; omega) ht.order (hl h z hz)

end CoulombDynamics.FinalTime.Maker
