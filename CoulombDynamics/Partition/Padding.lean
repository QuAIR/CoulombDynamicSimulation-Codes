module

public import CoulombDynamics.Partition.TransitCost
public import CoulombDynamics.Partition.Layout

/-!
# Choosing and charging the dyadic padding for a transfer
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Transit

open Window Execution

variable {s t k m w g H : ℕ}

def rankBits (s t : ℕ) := Nat.clog 2 (s+t)

theorem rankBits_le (h : s+t ≤ 2^k) : rankBits s t ≤ k :=
  Nat.clog_le_of_le_pow h

theorem rows_le (s t : ℕ) : s+t ≤ 2^(rankBits s t + 1) :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem pad_le (h : 0 < s+t) : 2^(rankBits s t + 1) ≤ 4*(s+t) := by
  unfold rankBits
  rw [pow_succ]
  rcases eq_or_lt_of_le (show 1 ≤ s+t by omega) with h'|h'
  · rw [← h']; simp
  have ht := Nat.pow_pred_clog_lt_self 2 h'
  rw [Nat.pred_eq_sub_one] at ht
  have hp := Nat.clog_pos (by decide : 1 < 2) h'
  have he : Nat.clog 2 (s+t) = Nat.clog 2 (s+t)-1+1 := by omega
  rw [he,pow_succ]
  omega

theorem row_le (hw : w ≤ H) (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Fintype.card (Window.Row w m g) ≤ 64*(H+1) := by
  have h₁ : Nat.clog 2 (2*m+1) ≤ H+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have : 0 < 2^H := by positivity
    omega
  have h₂ := Nat.clog_le_of_le_pow hg
  rw [Window.row_count]
  omega

theorem dual_bound (a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    rankBits a (a*b) ≤ 2*w := by
  apply rankBits_le
  rw [two_mul,pow_add]
  have he : a + a*b = a*(b+1) := by ring
  rw [he]
  exact Nat.mul_le_mul ha.le hb

/-- The parent comes first, followed by the row-major addresses of the
destination. All remaining rows of the sorting array are padding. -/
def packRows {T : Type} (s t : ℕ) (f : T → ℕ) (hf : Function.Injective f)
    (ht : ∀ x, f x < t) : (Fin s ⊕ T) ↪ Workspace.Routing.Index (rankBits s t+1) where
  toFun
    | .inl i => ⟨i.val,(i.isLt.trans_le (Nat.le_add_right ..)).trans_le (rows_le s t)⟩
    | .inr j => ⟨s+f j,(Nat.add_lt_add_left (ht j) _).trans_le (rows_le s t)⟩
  inj' := by
    rintro (i|i) (j|j) he
    · have hj : i.val = j.val := congrArg (@Fin.val (2^(rankBits s t+1))) he
      exact congrArg Sum.inl (Fin.ext hj)
    · have : i.val = s+f j := congrArg Fin.val he
      omega
    · have : s+f i = j.val := congrArg Fin.val he
      omega
    exact congrArg Sum.inr (hf (Nat.add_left_cancel (congrArg Fin.val he)))

end CoulombDynamics.Partition.Transit
