module

public import CoulombDynamics.Workspace.SignedAdd

/-!
# Signed comparisons, including both encodings of zero
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

variable {w : ℕ}

def negative (w : ℕ) : Network (Signed w) Unit :=
  let test := ((route Sum.inr).fork (constant _ 0)).thenNet (equal w)
  (bit (.inl ())).times test.negate

theorem run_negative (x : Bits (Signed w)) :
    (negative w).run x () = if signedValue x < 0 then 1 else 0 := by
  simp only [negative, run_times, run_negate, run_thenNet, run_fork, run_bit,
    run_route, run_constant, run_equal]
  change sign x * ((if magnitude x = 0 then 1 else 0) + 1) = _
  unfold signedValue polarity
  by_cases h : magnitude x = 0
  · simp [h]
  have hn : 0 < value (magnitude x) := by
    have hne := (value_injective w).ne h
    rw [value_zero] at hne
    omega
  generalize sign x = s
  fin_cases s <;> simp [h, hn]

def signedGe (w : ℕ) : Network (SignedPair w) Unit :=
  let u := (route Sum.inl).thenNet (negative w)
  let v := (route Sum.inr).thenNet (negative w)
  let rev := (route (Equiv.sumComm _ _)).thenNet (absGe w)
  chooseBit v (chooseBit u rev (fixed _ 1)) (chooseBit u (fixed _ 0) (absGe w))

theorem run_signedGe (x y : Bits (Signed w)) :
    (signedGe w).run (Sum.elim x y) () = if signedValue y ≤ signedValue x then 1 else 0 := by
  have he : Sum.elim x y ∘ (Equiv.sumComm _ _) = Sum.elim y x := by
    funext i
    cases i <;> rfl
  have hl : Sum.elim x y ∘ Sum.inl = x := rfl
  have hr : Sum.elim x y ∘ Sum.inr = y := rfl
  simp only [signedGe, run_chooseBit, run_thenNet, run_route, he, hl, hr, run_absGe,
    run_negative, run_fixed, ← natAbs_signedValue]
  by_cases hx : signedValue x < 0 <;> by_cases hy : signedValue y < 0 <;>
    simp [hx,hy, -natAbs_signedValue] <;> first | omega | (split_ifs <;> first | rfl | omega)

theorem size_negative (w : ℕ) : (negative w).size ≤ 26*w^2 + 152*w + 34 := by
  simp [negative]
  have := size_equal w
  omega

theorem size_signedGe (w : ℕ) : (signedGe w).size ≤ 169*w^2 + 1010*w + 280 := by
  simp [signedGe]
  have := size_absGe w
  have := size_negative w
  omega

end CoulombDynamics.Workspace.Network
