module

public import CoulombDynamics.Returns.ExampleClocks
public import CoulombDynamics.Endpoints.Lower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The sparser uniform schedule in the sixth-power family

For n = s^6 we put K = s^9 and T = 1. The two bounds on this
schedule differ by a factor of order s^3 before logarithmic factors.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Example

open Execution Model

variable {s g C n₀ : ℕ} {P : Parameters} {ε ε₀ c : ℝ} {b : Picture}
    {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {e : Record (s^11) g ↪ Bits U} {l : Timeline (Wires (s^6) U W)}

def sparseGap (s : ℕ) : ℝ := 1/(s:ℝ)^9
def sparse (s : ℕ) := List.replicate (s^9) (sparseGap s)
def sparseStart (n₀ : ℕ) (c : ℝ) := max 2 (max n₀ ⌈1/c⌉₊)

theorem sparse_time (hs : 2 ≤ s) : (↑(s^9:ℕ):ℝ) * sparseGap s = 1 := by
  rw [sparseGap,Nat.cast_pow,mul_one_div,div_self (by positivity)]

theorem sparse_scale (hs : 2 ≤ s) :
    sparseGap s = (↑(s^6:ℕ):ℝ)^(-3/2:ℝ) ∧
    sparseGap s / period s = Real.sqrt (s^6:ℕ) ∧
    Real.sqrt (s^6:ℕ) = (s:ℝ)^3 := by
  have hp : 0 < (s:ℝ) := by positivity
  have h : Real.sqrt (s^6:ℕ) = (s:ℝ)^3 := by
    rw [Nat.cast_pow,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hp.le,
      show (↑(6:ℕ):ℝ) * (1/2) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  refine ⟨?_,?_,h⟩
  · rw [sparseGap,Nat.cast_pow,← Real.rpow_natCast_mul hp.le,
      show (↑(6:ℕ):ℝ) * (-3/2) = -(↑(9:ℕ):ℝ) by norm_num,Real.rpow_neg hp.le,
      Real.rpow_natCast,one_div]
  rw [h,sparseGap,period]
  field_simp

theorem sparse_limits (hs : sparseStart n₀ c ≤ s) (hc : 0 < c)
    (hp : P.side = (s:ℝ)^2) :
    2 ≤ s ∧ n₀ ≤ s^6 ∧ detection (s^6) (P.cutoff (s^11)) ≤ sparseGap s ∧
    sparseGap s ≤ c*P.side/(↑(s^6:ℕ):ℝ) := by
  obtain ⟨hs,hm⟩ := max_le_iff.mp hs
  obtain ⟨hn,hl⟩ := max_le_iff.mp hm
  have h := scale_pos hs
  have h' : 1/c ≤ (s:ℝ)^5 :=
    (Nat.ceil_le.mp hl).trans (le_self_pow₀ h.le (by decide))
  refine ⟨hs,hn.trans (Nat.le_self_pow (by decide) s),?_,?_⟩
  · rw [detect hs hp,sparseGap]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.le (by decide))
  rw [hp,sparseGap,Nat.cast_pow]
  rw [div_le_iff₀ hc] at h'
  field_simp
  exact h'

theorem sparse_floor (hr : LowerRange g C c ε₀ n₀) (hg : 1 ≤ g)
    (hs : sparseStart n₀ c ≤ s) (hp : P.side = (s:ℝ)^2) (ha : P.Admissible (s^6) C)
    (he : 0 ≤ ε) (he' : ε ≤ ε₀)
    (hl : l.gaps = sparse s) (hret : ReturnsAt e b P ε l) :
    (∀ z ∈ l, s^6 ≤ 4*z.gates.length) ∧ s^15 ≤ 4*l.word.length := by
  obtain ⟨hs,hn,hd,hL⟩ := sparse_limits hs hr.1 hp
  obtain ⟨_,_,_,hf⟩ := hr.2.2.2.2 _ _ hn (Nat.succ_le_of_lt (by positivity)) (packing hs hg) P ha
  have h := (hf ε he he' b U W e).uniform hret hl hd hL
  rw [← pow_add] at h
  exact h

theorem sparse_lower (g C : ℕ) (hg : 0 < g) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ ∀ s : ℕ, N ≤ s →
      ∀ P : Parameters, P.side = (s:ℝ)^2 → P.Admissible (s^6) C →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ b : Picture,
      ∀ (U W : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W],
      ∀ (e : Record (s^11) g ↪ Bits U) (l : Timeline (Wires (s^6) U W)),
        l.gaps = sparse s → ReturnsAt e b P ε l → s^15 ≤ 4*l.word.length := by
  obtain ⟨c,δ,n₀,hr⟩ := lowerRange_exists g C hg
  refine ⟨δ,sparseStart n₀ c,hr.2.1,?_⟩
  intro s hs P hp ha ε he he' b U W _ _ _ _ e l hl hret
  exact (sparse_floor hr hg hs hp ha he he' hl hret).2

end CoulombDynamics.Returns.Example
