module

public import CoulombDynamics.Partition.TreeSolver

/-!
# A common clock for a sequence of partition trees

Every descendant within a tree reads the same translated clock. The
translation leaves the record labels, addresses and physical encoding
fixed. The last interval ends exactly at the requested duration.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n N Q P S w H m g : ℕ} {σ V : Type} {T ξ : ℝ}

namespace System

variable (D : System n m g N w σ V) (p : Span V)

/-- Only the time argument of the generator changes. -/
abbrev restart (u : ℝ) : System n m g N w σ V where
  pack := D.pack
  decode := D.decode
  index := D.index
  src := D.src
  blank := D.blank
  G s t := D.G s (u+t)
  decode_pack := D.decode_pack
  pack_decode := D.pack_decode
  smooth := ⟨fun s => (D.smooth.continuous s).comp (continuous_const.add continuous_id),
    fun s t => D.smooth.skew s (u+t)⟩
  recorded s t := D.recorded s (u+t)

theorem restart_input (u : ℝ) (a : Overhead) (H : ℕ)
    (hf : p.count ≤ p.slots N) (hS : p.slots N ≤ S) :
    (D.restart u).rootInput p a H hf hS = D.rootInput p a H hf hS := rfl

theorem restart_target (u d : ℝ) :
    (D.restart u).target p d * D.target p u = D.target p (u+d) := by
  let F := full (D.localTable p)
  have hc : Continuous F := (D.local_smooth p).full_continuous
  have hs : ∀ t, (F t)ᴴ = -F t := (D.local_smooth p).full_skew
  have h : Frame.ordered (fun t => F (u+t)) = fun t =>
      Frame.ordered F (u+t) * (Frame.ordered F u)ᴴ := by
    refine Frame.ordered_unique (hc.comp (continuous_const.add continuous_id))
      (fun t => hs (u+t)) ?_ ?_
    · intro t
      have ht := (Frame.ordered_deriv hc (u+t)).scomp t ((hasDerivAt_id' t).const_add u)
      simp only [one_smul] at ht
      apply (ht.mul_const (Frame.ordered F u)ᴴ).congr_deriv
      exact mul_assoc _ _ _
    rw [add_zero]
    exact (D.target_unitary p u).2
  change Frame.ordered (fun t => F (u+t)) d * Frame.ordered F u = Frame.ordered F (u+d)
  rw [h]
  dsimp only
  rw [mul_assoc, show (Frame.ordered F u)ᴴ * Frame.ordered F u = 1 from
    (D.target_unitary p u).1, mul_one]

variable {D p}

theorem Valid.restart (h : D.Valid p Q P ξ T) {u d : ℝ}
    (hu : 0 ≤ u) (he : u+d ≤ T) : (D.restart u).Valid p Q P ξ d := by
  have hm {t : ℝ} (ht : t ∈ Set.Icc 0 d) : u+t ∈ Set.Icc 0 T :=
    ⟨add_nonneg hu ht.1,(add_le_add_right ht.2 _).trans he⟩
  refine ⟨h.den,h.fits,h.load,?_,?_,?_⟩
  · exact fun s => ((D.restart u).roster_smooth p).continuous s |>.continuousOn
  · exact fun s _ ht => h.bounded.norm s _ (hm ht)
  · exact fun s _ ht => h.bounded.size s _ (hm ht)

end System

namespace LongClock

/-- A polynomial reciprocal fitting every internal palette. -/
def rate : Overhead := 393216 * Overhead.input^2

def count (Q : ℕ) (T : ℝ) : ℕ := ⌈(rate Q : ℝ) * T⌉₊

def gap (Q : ℕ) (T : ℝ) := T / (count Q T : ℝ)

def start (Q : ℕ) (T : ℝ) (i : ℕ) := i * gap Q T

@[simp] theorem count_zero (Q : ℕ) : count Q 0 = 0 := by simp [count]

theorem positive (hQ : 4 ≤ Q) : 0 < (rate Q : ℝ) := by
  change 0 < (↑(393216 * Q^2 : ℕ) : ℝ)
  positivity

theorem count_le (hT : 0 ≤ T) (Q : ℕ) :
    (count Q T : ℝ) ≤ ((rate Q : ℝ)+1)*(1+T) := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ (rate Q : ℝ) * T by positivity)
  unfold count
  linarith [Nat.cast_nonneg (α:=ℝ) (rate Q)]

theorem gap_nonneg (hT : 0 ≤ T) (Q : ℕ) : 0 ≤ gap Q T := by
  unfold gap
  positivity

theorem gap_le (hQ : 4 ≤ Q) : gap Q T ≤ step Q := by
  by_cases h : count Q T = 0
  · simpa [gap,h] using (step_pos hQ).le
  have hp : 0 < (count Q T : ℝ) := by positivity
  have hr := positive hQ
  have hr' : (rate Q : ℝ) = 393216 * (Q : ℝ)^2 := by
    change (↑(393216 * Q^2 : ℕ) : ℝ) = _
    push_cast
    rfl
  have hu := step_lower hQ
  rw [← hr'] at hu
  refine le_trans ((div_le_iff₀ hp).mpr ?_) hu
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hr,mul_comm]
  exact Nat.le_ceil _

theorem start_zero (Q : ℕ) (T : ℝ) : start Q T 0 = 0 := by simp [start]

theorem start_succ (Q : ℕ) (T : ℝ) (i : ℕ) :
    start Q T (i+1) = start Q T i + gap Q T := by simp [start,add_mul]

theorem finish (hQ : 4 ≤ Q) (hT : 0 ≤ T) : start Q T (count Q T) = T := by
  rcases hT.eq_or_lt with h|h
  · rw [← h,count_zero,start_zero]
  have hp : 0 < count Q T := Nat.ceil_pos.mpr (mul_pos (positive hQ) h)
  rw [start,gap,mul_div_cancel₀ _ (by positivity)]

theorem interval (hQ : 4 ≤ Q) (hT : 0 ≤ T) {i : ℕ} (hi : i < count Q T) :
    0 ≤ start Q T i ∧ start Q T i + gap Q T ≤ T := by
  have hd := gap_nonneg hT Q
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hd,?_⟩
  rw [← start_succ]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd).trans_eq (finish hQ hT)

end LongClock

end CoulombDynamics.Partition.Window
